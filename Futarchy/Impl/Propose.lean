import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslPubkeyQuery
import Futarchy.Layout

/-!
# Futarchy.Impl.Propose (Ops 1 and 2)

- Op 1 `CreateProposal`: initializes the exact 144-byte `GovProposal` account (`"GVRP"`) and strictly increments
  `realm.nextProposalId`.
- Op 2 `OpenMarket`: creates the canonical `FutarchyMarket` PDA `["futm", realm, proposal]` (`"FUTM"`).
-/
set_option autoImplicit false

namespace Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt

/-! ### Op 1 `CreateProposal` -/

accounts Propose := realm, proposal, baseMint

structure Proposed where
  actionKind     : UInt8
  targetKind     : UInt8
  newValue       : UInt64
  targetKey      : Pubkey
  receiptProgram : Pubkey
  realm          : Pubkey
  number         : UInt64
  period         : UInt64
  supply         : UInt64

structure Opened where
  votingEnd  : UInt64
  nextNumber : UInt64

open Propose in
/-- Op 1. Data: `[1, actionKind, targetKind, newValue : u64, targetKey : 32, receiptProgram : 32]` (75 bytes). -/
@[inline] def proposeHandler (_now : UInt64) : Handler 2 (Fin count) 75 Proposed Opened where
  targets := DslBranch.vec2 realm proposal
  specs := [
    (realm, { realmSpec with writable := true }),
    (proposal, {
      writable := true
      signer := true
      owner := .program
      minSize := GovProposal.size
      exactSize := some GovProposal.size
      tag := some (GovProposal.magicOff, 0)
      errTag := Err.accountAlreadyInitialized }),
    (baseMint, { minSize := 82 })
  ]
  distinct := [(realm, proposal)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 75) Err.invalidInstructionData
    Query.check (← Query.same (.field realm FutarchyRealm.baseMintOff) (.account baseMint)) FErr.mintMismatch
    let kind ← Query.argByteAt 1
    Query.check (kind <= VETO) FErr.badParams
    let supply ← Query.word baseMint 36
    return ⟨kind, ← Query.argByteAt 2, ← Query.arg 3, ← argPubkey 11, ← argPubkey 43,
      ← readKey realm,
      ← Query.word realm FutarchyRealm.nextProposalIdOff,
      ← Query.word realm FutarchyRealm.tradingPeriodSlotsOff,
      supply⟩
  compute := fun v slot => do
    let votingEnd ← Scalar.add slot v.period
    let nextNumber ← Scalar.add v.number 1
    return ⟨votingEnd, nextNumber⟩
  fields := fun i v _ new => DslBranch.vec2
    (Writes.put FutarchyRealm.nextProposalIdOff new.nextNumber Writes.nil)
    (Writes.put GovProposal.magicOff (proposalOpenWord v.actionKind v.targetKind) <|
      putPubkey GovProposal.realmOff v.realm <|
      Writes.put GovProposal.proposalIdOff v.number <|
      putPubkey GovProposal.targetKeyOff v.targetKey <|
      putPubkey GovProposal.receiptProgramOff v.receiptProgram <|
      Writes.put GovProposal.newValueOff v.newValue <|
      Writes.put GovProposal.votingEndSlotOff new.votingEnd <|
      Writes.put GovProposal.snapshotSupplyOff v.supply <|
      Writes.put GovProposal.yesVotesOff 0 Writes.nil) i
  event := fun v _ new => ⟨1, v.number, new.votingEnd, v.supply, 0⟩

/-! ### Op 2 `OpenMarket` -/

accounts OpenMarket := realm, proposal, market, creator, sys

structure MarketView where
  realm        : Pubkey
  proposal     : Pubkey
  creator      : Pubkey
  endSlot      : UInt64
  thresholdBps : UInt64

/-- Canonical `FutarchyMarket` PDA `["futm", realm, proposal]`. -/
@[inline] def marketCreate : CreateCall (Fin OpenMarket.count) MarketView Unit where
  address := {
    tag := TAG_FUT_MARKET
    seed1 := .account OpenMarket.realm
    seed2 := .account OpenMarket.proposal
    account := OpenMarket.market
    err := FErr.pdaMismatch }
  payer := OpenMarket.creator
  system := OpenMarket.sys
  size := FutarchyMarket.size
  contents := fun v slot _ _ =>
    Writes.put FutarchyMarket.magicOff marketHeadWord <|
    putPubkey FutarchyMarket.realmOff v.realm <|
    putPubkey FutarchyMarket.proposalOff v.proposal <|
    putPubkey FutarchyMarket.lpOwnerOff v.creator <|
    Writes.put FutarchyMarket.startSlotOff slot <|
    Writes.put FutarchyMarket.endSlotOff v.endSlot <|
    Writes.put FutarchyMarket.lastTwapSlotOff slot <|
    Writes.put FutarchyMarket.thresholdBpsOff v.thresholdBps <|
    Writes.put FutarchyMarket.passBaseOff 0 <|
    Writes.put FutarchyMarket.passQuoteOff 0 <|
    Writes.put FutarchyMarket.failBaseOff 0 <|
    Writes.put FutarchyMarket.failQuoteOff 0 <|
    Writes.put FutarchyMarket.passTwapNumOff 0 <|
    Writes.put FutarchyMarket.failTwapNumOff 0 <|
    Writes.put FutarchyMarket.totalBaseOff 0 <|
    Writes.put FutarchyMarket.totalQuoteOff 0 Writes.nil

open OpenMarket in
/-- Op 2. Data: `[2]` (1 byte). Creates canonical market PDA `["futm", realm, proposal]`. -/
@[inline] def openMarketHandler (_now : UInt64) : Handler 0 (Fin count) 1 MarketView Unit where
  targets := fun i => Fin.elim0 i
  specs := [
    (realm, realmSpec),
    (proposal, proposalSpec false),
    (market, { writable := true }),
    (creator, { signer := true, writable := true })
  ]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    Query.check (← Query.same (.field proposal GovProposal.realmOff) (.account realm)) FErr.realmMismatch
    Query.check ((← Query.byte proposal GovProposal.passedOff) == 0) FErr.alreadyFinalized
    return ⟨← readKey realm, ← readKey proposal, ← readKey creator,
      ← Query.word proposal GovProposal.votingEndSlotOff,
      ← Query.word realm FutarchyRealm.passThresholdBpsOff⟩
  compute := fun v slot => Scalar.require (slot < v.endSlot) FErr.marketClosed
  fields := fun i => Fin.elim0 i
  event := fun v slot _ => ⟨2, slot, v.endSlot, v.thresholdBps, 0⟩

end Futarchy
