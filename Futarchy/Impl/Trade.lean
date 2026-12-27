import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslPubkeyQuery
import Futarchy.Layout

/-!
# Futarchy.Impl.Trade (Ops 10 and 11)

Conditional constant-product decision market swaps with zero CPIs:
- Op 10 `TradePass`: updates BOTH Pass & Fail TWAP accumulators up to `now`, then executes a
  constant-product swap strictly inside the Pass world (`market.pass*`, `position.pass*`).
- Op 11 `TradeFail`: same, strictly inside the Fail world (`market.fail*`, `position.fail*`).

`dir = 0`: sell Base for Quote (`out = mulDiv amt resQuote (resBase + amt)`).
`dir = 1`: sell Quote for Base (`out = mulDiv amt resBase (resQuote + amt)`).
-/
set_option autoImplicit false

namespace Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery

accounts TradeAcc := market, position, owner

structure TradeView where
  dir          : UInt8
  amount       : UInt64
  endSlot      : UInt64
  lastTwapSlot : UInt64
  passBase     : UInt64
  passQuote    : UInt64
  failBase     : UInt64
  failQuote    : UInt64
  passTwapNum  : UInt64
  failTwapNum  : UInt64
  posBase      : UInt64
  posQuote     : UInt64

structure TradeOut where
  passTwapNum : UInt64
  failTwapNum : UInt64
  newResBase  : UInt64
  newResQuote : UInt64
  newPosBase  : UInt64
  newPosQuote : UInt64
  outAmt      : UInt64

/-- Shared TWAP flush + constant-product swap calculation. -/
@[inline] def computeTrade (v : TradeView) (slot : UInt64) (isPass : Bool) : Scalar TradeOut := do
  Scalar.require (slot < v.endSlot) FErr.marketClosed
  let dt ← Scalar.sub slot v.lastTwapSlot
  let passPrice ← clampedSpotPrice v.passBase v.passQuote
  let failPrice ← clampedSpotPrice v.failBase v.failQuote
  let passAdd ← Scalar.mulDiv dt passPrice 1
  let failAdd ← Scalar.mulDiv dt failPrice 1
  let passTwap' ← Scalar.add v.passTwapNum passAdd
  let failTwap' ← Scalar.add v.failTwapNum failAdd
  let resBase := if isPass then v.passBase else v.failBase
  let resQuote := if isPass then v.passQuote else v.failQuote
  if v.dir == 0 then do
    -- Sell base for quote
    let newPosBase ← Scalar.sub v.posBase v.amount
    let denom ← Scalar.add resBase v.amount
    let out ← Scalar.mulDiv v.amount resQuote denom
    Scalar.require (out > 0 && out < resQuote) FErr.zeroOutput
    let newResQuote ← Scalar.sub resQuote out
    let newPosQuote ← Scalar.add v.posQuote out
    return ⟨passTwap', failTwap', denom, newResQuote, newPosBase, newPosQuote, out⟩
  else do
    -- Sell quote for base
    let newPosQuote ← Scalar.sub v.posQuote v.amount
    let denom ← Scalar.add resQuote v.amount
    let out ← Scalar.mulDiv v.amount resBase denom
    Scalar.require (out > 0 && out < resBase) FErr.zeroOutput
    let newResBase ← Scalar.sub resBase out
    let newPosBase ← Scalar.add v.posBase out
    return ⟨passTwap', failTwap', newResBase, denom, newPosBase, newPosQuote, out⟩

open TradeAcc in
/-- Op 10 `TradePass`. Data: `[10, dir : u8, amount : u64]` (10 bytes). -/
@[inline] def tradePassHandler (_now : UInt64) : Handler 2 (Fin count) 10 TradeView TradeOut where
  targets := DslBranch.vec2 market position
  specs := [
    (market, marketSpec true),
    (position, posSpec true),
    (owner, { signer := true })
  ]
  distinct := [(market, position)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 10) Err.invalidInstructionData
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    let pb ← Query.word market FutarchyMarket.passBaseOff
    let pq ← Query.word market FutarchyMarket.passQuoteOff
    let fb ← Query.word market FutarchyMarket.failBaseOff
    let fq ← Query.word market FutarchyMarket.failQuoteOff
    Query.check (pb > 0 && pq > 0 && fb > 0 && fq > 0) FErr.marketNotReady
    let dir ← Query.argByteAt 1
    Query.check (dir <= 1) FErr.badParams
    let amt ← Query.arg 2
    Query.check (amt > 0) FErr.badParams
    return ⟨dir, amt,
      ← Query.word market FutarchyMarket.endSlotOff,
      ← Query.word market FutarchyMarket.lastTwapSlotOff,
      pb, pq, fb, fq,
      ← Query.word market FutarchyMarket.passTwapNumOff,
      ← Query.word market FutarchyMarket.failTwapNumOff,
      ← Query.word position TraderPosition.passBaseOff,
      ← Query.word position TraderPosition.passQuoteOff⟩
  compute := fun v slot => computeTrade v slot true
  fields := fun i _ slot out => DslBranch.vec2
    (Writes.put FutarchyMarket.lastTwapSlotOff slot <|
     Writes.put FutarchyMarket.passBaseOff out.newResBase <|
     Writes.put FutarchyMarket.passQuoteOff out.newResQuote <|
     Writes.put FutarchyMarket.passTwapNumOff out.passTwapNum <|
     Writes.put FutarchyMarket.failTwapNumOff out.failTwapNum Writes.nil)
    (Writes.put TraderPosition.passBaseOff out.newPosBase <|
     Writes.put TraderPosition.passQuoteOff out.newPosQuote Writes.nil) i
  event := fun v _ out => ⟨10, v.dir.toUInt64, v.amount, out.outAmt, out.newResQuote⟩

open TradeAcc in
/-- Op 11 `TradeFail`. Data: `[11, dir : u8, amount : u64]` (10 bytes). -/
@[inline] def tradeFailHandler (_now : UInt64) : Handler 2 (Fin count) 10 TradeView TradeOut where
  targets := DslBranch.vec2 market position
  specs := [
    (market, marketSpec true),
    (position, posSpec true),
    (owner, { signer := true })
  ]
  distinct := [(market, position)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 10) Err.invalidInstructionData
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    let pb ← Query.word market FutarchyMarket.passBaseOff
    let pq ← Query.word market FutarchyMarket.passQuoteOff
    let fb ← Query.word market FutarchyMarket.failBaseOff
    let fq ← Query.word market FutarchyMarket.failQuoteOff
    Query.check (pb > 0 && pq > 0 && fb > 0 && fq > 0) FErr.marketNotReady
    let dir ← Query.argByteAt 1
    Query.check (dir <= 1) FErr.badParams
    let amt ← Query.arg 2
    Query.check (amt > 0) FErr.badParams
    return ⟨dir, amt,
      ← Query.word market FutarchyMarket.endSlotOff,
      ← Query.word market FutarchyMarket.lastTwapSlotOff,
      pb, pq, fb, fq,
      ← Query.word market FutarchyMarket.passTwapNumOff,
      ← Query.word market FutarchyMarket.failTwapNumOff,
      ← Query.word position TraderPosition.failBaseOff,
      ← Query.word position TraderPosition.failQuoteOff⟩
  compute := fun v slot => computeTrade v slot false
  fields := fun i _ slot out => DslBranch.vec2
    (Writes.put FutarchyMarket.lastTwapSlotOff slot <|
     Writes.put FutarchyMarket.failBaseOff out.newResBase <|
     Writes.put FutarchyMarket.failQuoteOff out.newResQuote <|
     Writes.put FutarchyMarket.passTwapNumOff out.passTwapNum <|
     Writes.put FutarchyMarket.failTwapNumOff out.failTwapNum Writes.nil)
    (Writes.put TraderPosition.failBaseOff out.newPosBase <|
     Writes.put TraderPosition.failQuoteOff out.newPosQuote Writes.nil) i
  event := fun v _ out => ⟨11, v.dir.toUInt64, v.amount, out.outAmt, out.newResQuote⟩

end Futarchy
