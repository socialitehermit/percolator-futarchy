import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslPubkeyQuery
import Futarchy.Layout

/-!
# Futarchy.Impl.Decide (Ops 12 and 13)

- Op 12 `FinalizeMarket` (permissionless, 0 CPIs): flushes final TWAP up to `endSlot`, compares
  `passAvg * 10000 > failAvg * (10000 + thresholdBps)` (via overflow-safe `passWinsU64`), sets
  `market.outcome := 1` (pass) or `2` (fail), and updates `GovProposal.passed` (`1` or `0`),
  `GovProposal.snapshotSupply := windowSlots`, `GovProposal.yesVotes := passAvg`.
- Op 13 `ExecuteVeto` (permissionless, 0 CPIs): when a `VETO` proposal (`actionKind = 3`) has
  passed (`passed = 1`, `vetoMarket.outcome = 1`) targeting `targetProp`, marks `targetProp.passed := 2`.
-/
set_option autoImplicit false

namespace Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery

/-! ### Op 12 `FinalizeMarket` -/

accounts FinalizeAcc := realm, proposal, market

structure FinalizeView where
  propFirst    : UInt64
  mktFirst     : UInt64
  startSlot    : UInt64
  endSlot      : UInt64
  lastTwapSlot : UInt64
  thresholdBps : UInt64
  passBase     : UInt64
  passQuote    : UInt64
  failBase     : UInt64
  failQuote    : UInt64
  passTwapNum  : UInt64
  failTwapNum  : UInt64

structure FinalizeOut where
  passTwapNum : UInt64
  failTwapNum : UInt64
  windowSlots : UInt64
  passAvg     : UInt64
  failAvg     : UInt64
  passWins    : Bool

open FinalizeAcc in
/-- Op 12. Data: `[12]` (1 byte). Permissionless. -/
@[inline] def finalizeHandler (_now : UInt64) : Handler 2 (Fin count) 1 FinalizeView FinalizeOut where
  targets := DslBranch.vec2 proposal market
  specs := [
    (realm, realmSpec),
    (proposal, proposalSpec true),
    (market, marketSpec true)
  ]
  distinct := [(proposal, market)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    Query.check (← Query.same (.field proposal GovProposal.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field market FutarchyMarket.proposalOff) (.account proposal)) FErr.marketMismatch
    Query.check ((← Query.byte proposal GovProposal.passedOff) == 0) FErr.alreadyFinalized
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    let pb ← Query.word market FutarchyMarket.passBaseOff
    let pq ← Query.word market FutarchyMarket.passQuoteOff
    let fb ← Query.word market FutarchyMarket.failBaseOff
    let fq ← Query.word market FutarchyMarket.failQuoteOff
    return ⟨
      ← Query.word proposal GovProposal.magicOff,
      ← Query.word market FutarchyMarket.magicOff,
      ← Query.word market FutarchyMarket.startSlotOff,
      ← Query.word market FutarchyMarket.endSlotOff,
      ← Query.word market FutarchyMarket.lastTwapSlotOff,
      ← Query.word market FutarchyMarket.thresholdBpsOff,
      pb, pq, fb, fq,
      ← Query.word market FutarchyMarket.passTwapNumOff,
      ← Query.word market FutarchyMarket.failTwapNumOff⟩
  compute := fun v slot => do
    Scalar.require (slot >= v.endSlot) FErr.marketOpen
    let windowSlots ← Scalar.sub v.endSlot v.startSlot
    Scalar.require (windowSlots > 0) FErr.badParams
    if v.passBase == 0 || v.passQuote == 0 || v.failBase == 0 || v.failQuote == 0 then
      return ⟨0, 0, 0, 0, 0, false⟩
    else do
      let dt ← Scalar.sub v.endSlot v.lastTwapSlot
      let passPrice ← clampedSpotPrice v.passBase v.passQuote
      let failPrice ← clampedSpotPrice v.failBase v.failQuote
      let passAdd ← Scalar.mulDiv dt passPrice 1
      let failAdd ← Scalar.mulDiv dt failPrice 1
      let passTwap' ← Scalar.add v.passTwapNum passAdd
      let failTwap' ← Scalar.add v.failTwapNum failAdd
      let passAvg := passTwap' / windowSlots
      let failAvg := failTwap' / windowSlots
      let wins ← passWinsU64 passAvg failAvg v.thresholdBps
      return ⟨passTwap', failTwap', windowSlots, passAvg, failAvg, wins⟩
  fields := fun i v _ out => DslBranch.vec2
    (Writes.put GovProposal.magicOff (setByte4 v.propFirst (if out.passWins then 1 else 0)) <|
     Writes.put GovProposal.snapshotSupplyOff out.windowSlots <|
     Writes.put GovProposal.yesVotesOff out.passAvg Writes.nil)
    (Writes.put FutarchyMarket.magicOff (setByte4 v.mktFirst (if out.passWins then OUTCOME_PASS else OUTCOME_FAIL)) <|
     Writes.put FutarchyMarket.lastTwapSlotOff v.endSlot <|
     Writes.put FutarchyMarket.passTwapNumOff out.passTwapNum <|
     Writes.put FutarchyMarket.failTwapNumOff out.failTwapNum Writes.nil) i
  event := fun _ _ out => ⟨12, if out.passWins then 1 else 2, out.passAvg, out.failAvg, out.windowSlots⟩

/-! ### Op 13 `ExecuteVeto` -/

accounts VetoAcc := realm, vetoProp, vetoMarket, targetProp

structure VetoView where
  targetFirst : UInt64
  targetId    : UInt64

open VetoAcc in
/-- Op 13. Data: `[13]` (1 byte). Permissionless. -/
@[inline] def executeVetoHandler (_now : UInt64) : Handler 1 (Fin count) 1 VetoView Unit where
  targets := fun _ => targetProp
  specs := [
    (realm, realmSpec),
    (vetoProp, proposalSpec false),
    (vetoMarket, marketSpec false),
    (targetProp, proposalSpec true)
  ]
  distinct := [(vetoProp, targetProp)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    Query.check (← Query.same (.field vetoProp GovProposal.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field targetProp GovProposal.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field vetoMarket FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field vetoMarket FutarchyMarket.proposalOff) (.account vetoProp)) FErr.marketMismatch
    Query.check ((← Query.byte vetoProp GovProposal.actionKindOff) == VETO) FErr.proposalInvalid
    Query.check ((← Query.byte vetoProp GovProposal.passedOff) == 1) FErr.proposalInvalid
    Query.check ((← Query.byte vetoMarket FutarchyMarket.outcomeOff) == OUTCOME_PASS) FErr.proposalInvalid
    Query.check ((← Query.byte targetProp GovProposal.actionKindOff) != VETO) FErr.proposalInvalid
    Query.check ((← Query.byte targetProp GovProposal.passedOff) == 1) FErr.proposalInvalid
    Query.check (← Query.same (.field vetoProp GovProposal.targetKeyOff) (.account targetProp)) FErr.proposalInvalid
    let targetId ← Query.word targetProp GovProposal.proposalIdOff
    Query.check ((← Query.word vetoProp GovProposal.newValueOff) == targetId) FErr.proposalInvalid
    return ⟨← Query.word targetProp GovProposal.magicOff, targetId⟩
  compute := fun _ _ => Pure.pure ()
  fields := fun _ v _ _ =>
    Writes.put GovProposal.magicOff (setByte4 v.targetFirst 2) Writes.nil
  event := fun v slot _ => ⟨13, v.targetId, slot, 0, 0⟩

end Futarchy
