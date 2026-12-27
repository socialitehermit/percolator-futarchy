import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import Futarchy.Layout

/-!
# Futarchy.Impl.Seed (Ops 3 and 4)

One-time initial liquidity seeding by `market.lpOwner` (1 SPL `TransferChecked` CPI each).
When the second side is seeded (so both `passBase > 0` and `passQuote > 0`), `startSlot` and
`lastTwapSlot` snap to the current slot so TWAP measures the exact live trading window.
-/
set_option autoImplicit false

namespace Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPubkeyQuery

/-! ### Op 3 `SeedBase` -/

accounts SeedBase := realm, market, lpOwner, lpBase, baseMint, baseVault, tokenProgram

structure SeedView where
  amount    : UInt64
  decimals  : UInt8
  endSlot   : UInt64
  otherLive : Bool
  total     : UInt64
  startSlot : UInt64
  lastTwap  : UInt64

structure SeedOut where
  newTotal  : UInt64
  startSlot : UInt64
  lastTwap  : UInt64

open SeedBase in
def seedBaseTransfer : SplTransferCall (Fin count) SeedView SeedOut where
  tokProg := tokenProgram
  src := lpBase
  mint := baseMint
  dst := baseVault
  auth := .signer lpOwner
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open SeedBase in
/-- Op 3. Data: `[3, amount : u64]` (9 bytes). -/
@[inline] def seedBaseHandler (_now : UInt64) : Handler 1 (Fin count) 9 SeedView SeedOut where
  targets := fun _ => market
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (lpOwner, { signer := true }),
    (baseMint, { minSize := 82 })
  ]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 9) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field market FutarchyMarket.lpOwnerOff) (.account lpOwner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.baseMintOff) (.account baseMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.baseVaultOff) (.account baseVault)) FErr.vaultMismatch
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    Query.check ((← Query.word market FutarchyMarket.passBaseOff) == 0) FErr.alreadySeeded
    let amt ← Query.arg 1
    Query.check (amt > 0) FErr.badParams
    let pq ← Query.word market FutarchyMarket.passQuoteOff
    return ⟨amt, ← Query.byte baseMint 44,
      ← Query.word market FutarchyMarket.endSlotOff,
      pq > 0,
      ← Query.word market FutarchyMarket.totalBaseOff,
      ← Query.word market FutarchyMarket.startSlotOff,
      ← Query.word market FutarchyMarket.lastTwapSlotOff⟩
  compute := fun v slot => do
    Scalar.require (slot < v.endSlot) FErr.marketClosed
    let newTotal ← Scalar.add v.total v.amount
    let sSlot := if v.otherLive then slot else v.startSlot
    let lSlot := if v.otherLive then slot else v.lastTwap
    return ⟨newTotal, sSlot, lSlot⟩
  fields := fun _ v _ out =>
    Writes.put FutarchyMarket.startSlotOff out.startSlot <|
    Writes.put FutarchyMarket.lastTwapSlotOff out.lastTwap <|
    Writes.put FutarchyMarket.passBaseOff v.amount <|
    Writes.put FutarchyMarket.failBaseOff v.amount <|
    Writes.put FutarchyMarket.totalBaseOff out.newTotal Writes.nil
  event := fun v _ out => ⟨3, v.amount, out.newTotal, out.startSlot, 0⟩
  after := fun v _ out p => seedBaseTransfer.run v out p

/-! ### Op 4 `SeedQuote` -/

accounts SeedQuote := realm, market, lpOwner, lpQuote, quoteMint, quoteVault, tokenProgram

open SeedQuote in
def seedQuoteTransfer : SplTransferCall (Fin count) SeedView SeedOut where
  tokProg := tokenProgram
  src := lpQuote
  mint := quoteMint
  dst := quoteVault
  auth := .signer lpOwner
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open SeedQuote in
/-- Op 4. Data: `[4, amount : u64]` (9 bytes). -/
@[inline] def seedQuoteHandler (_now : UInt64) : Handler 1 (Fin count) 9 SeedView SeedOut where
  targets := fun _ => market
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (lpOwner, { signer := true }),
    (quoteMint, { minSize := 82 })
  ]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 9) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field market FutarchyMarket.lpOwnerOff) (.account lpOwner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.quoteMintOff) (.account quoteMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.quoteVaultOff) (.account quoteVault)) FErr.vaultMismatch
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    Query.check ((← Query.word market FutarchyMarket.passQuoteOff) == 0) FErr.alreadySeeded
    let amt ← Query.arg 1
    Query.check (amt > 0) FErr.badParams
    let pb ← Query.word market FutarchyMarket.passBaseOff
    return ⟨amt, ← Query.byte quoteMint 44,
      ← Query.word market FutarchyMarket.endSlotOff,
      pb > 0,
      ← Query.word market FutarchyMarket.totalQuoteOff,
      ← Query.word market FutarchyMarket.startSlotOff,
      ← Query.word market FutarchyMarket.lastTwapSlotOff⟩
  compute := fun v slot => do
    Scalar.require (slot < v.endSlot) FErr.marketClosed
    let newTotal ← Scalar.add v.total v.amount
    let sSlot := if v.otherLive then slot else v.startSlot
    let lSlot := if v.otherLive then slot else v.lastTwap
    return ⟨newTotal, sSlot, lSlot⟩
  fields := fun _ v _ out =>
    Writes.put FutarchyMarket.startSlotOff out.startSlot <|
    Writes.put FutarchyMarket.lastTwapSlotOff out.lastTwap <|
    Writes.put FutarchyMarket.passQuoteOff v.amount <|
    Writes.put FutarchyMarket.failQuoteOff v.amount <|
    Writes.put FutarchyMarket.totalQuoteOff out.newTotal Writes.nil
  event := fun v _ out => ⟨4, v.amount, out.newTotal, out.startSlot, 0⟩
  after := fun v _ out p => seedQuoteTransfer.run v out p

end Futarchy
