import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslPubkeyQuery
import Futarchy.Layout

/-!
# Futarchy.Impl.Position (Ops 5, 6, 7, 8, 9)

- Op 5 `OpenPosition`: creates canonical `TraderPosition` PDA `["futp", market, owner]`.
- Op 6 `DepositBase` / Op 7 `DepositQuote`: 1:1 conditional mint (`pass += amt`, `fail += amt`, `total += amt`).
- Op 8 `MergeBase` / Op 9 `MergeQuote`: 1:1 conditional burn (`pass -= amt`, `fail -= amt`, `total -= amt`)
  with PDA-signed SPL `TransferChecked` back out of the realm vault.
-/
set_option autoImplicit false

namespace Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt

/-! ### Op 5 `OpenPosition` -/

accounts OpenPos := market, position, owner, sys

structure OpenPosView where
  market : Pubkey
  owner  : Pubkey

@[inline] def positionCreate : CreateCall (Fin OpenPos.count) OpenPosView Unit where
  address := {
    tag := TAG_FUT_POS
    seed1 := .account OpenPos.market
    seed2 := .account OpenPos.owner
    account := OpenPos.position
    err := FErr.pdaMismatch }
  payer := OpenPos.owner
  system := OpenPos.sys
  size := TraderPosition.size
  contents := fun v _ _ _ =>
    Writes.put TraderPosition.magicOff posHeadWord <|
    putPubkey TraderPosition.marketOff v.market <|
    putPubkey TraderPosition.ownerOff v.owner <|
    Writes.put TraderPosition.passBaseOff 0 <|
    Writes.put TraderPosition.passQuoteOff 0 <|
    Writes.put TraderPosition.failBaseOff 0 <|
    Writes.put TraderPosition.failQuoteOff 0 Writes.nil

open OpenPos in
/-- Op 5. Data: `[5]` (1 byte). -/
@[inline] def openPosHandler (_now : UInt64) : Handler 0 (Fin count) 1 OpenPosView Unit where
  targets := fun i => Fin.elim0 i
  specs := [
    (market, marketSpec false),
    (position, { writable := true }),
    (owner, { signer := true, writable := true })
  ]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    return ⟨← readKey market, ← readKey owner⟩
  compute := fun _ _ => Pure.pure ()
  fields := fun i => Fin.elim0 i
  event := fun _ slot _ => ⟨5, slot, 0, 0, 0⟩

/-! ### Shared view/out for Deposit & Merge -/

structure SplitMergeView where
  amount   : UInt64
  decimals : UInt8
  bump     : UInt8
  endSlot  : UInt64
  posPass  : UInt64
  posFail  : UInt64
  mktTotal : UInt64

structure SplitMergeOut where
  newPass  : UInt64
  newFail  : UInt64
  newTotal : UInt64

/-! ### Op 6 `DepositBase` -/

accounts DepositBase := realm, market, position, owner, srcBase, baseMint, baseVault, tokenProgram

open DepositBase in
def depositBaseTransfer : SplTransferCall (Fin count) SplitMergeView SplitMergeOut where
  tokProg := tokenProgram
  src := srcBase
  mint := baseMint
  dst := baseVault
  auth := .signer owner
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open DepositBase in
/-- Op 6. Data: `[6, amount : u64]` (9 bytes). -/
@[inline] def depositBaseHandler (_now : UInt64) : Handler 2 (Fin count) 9 SplitMergeView SplitMergeOut where
  targets := DslBranch.vec2 market position
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (position, posSpec true),
    (owner, { signer := true }),
    (baseMint, { minSize := 82 })
  ]
  distinct := [(market, position)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 9) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.baseMintOff) (.account baseMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.baseVaultOff) (.account baseVault)) FErr.vaultMismatch
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    let amt ← Query.arg 1
    Query.check (amt > 0) FErr.badParams
    return ⟨amt, ← Query.byte baseMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      ← Query.word market FutarchyMarket.endSlotOff,
      ← Query.word position TraderPosition.passBaseOff,
      ← Query.word position TraderPosition.failBaseOff,
      ← Query.word market FutarchyMarket.totalBaseOff⟩
  compute := fun v slot => do
    Scalar.require (slot < v.endSlot) FErr.marketClosed
    let np ← Scalar.add v.posPass v.amount
    let nf ← Scalar.add v.posFail v.amount
    let nt ← Scalar.add v.mktTotal v.amount
    return ⟨np, nf, nt⟩
  fields := fun i _ _ out => DslBranch.vec2
    (Writes.put FutarchyMarket.totalBaseOff out.newTotal Writes.nil)
    (Writes.put TraderPosition.passBaseOff out.newPass <|
     Writes.put TraderPosition.failBaseOff out.newFail Writes.nil) i
  event := fun v _ out => ⟨6, v.amount, out.newPass, out.newFail, out.newTotal⟩
  after := fun v _ out p => depositBaseTransfer.run v out p

/-! ### Op 7 `DepositQuote` -/

accounts DepositQuote := realm, market, position, owner, srcQuote, quoteMint, quoteVault, tokenProgram

open DepositQuote in
def depositQuoteTransfer : SplTransferCall (Fin count) SplitMergeView SplitMergeOut where
  tokProg := tokenProgram
  src := srcQuote
  mint := quoteMint
  dst := quoteVault
  auth := .signer owner
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open DepositQuote in
/-- Op 7. Data: `[7, amount : u64]` (9 bytes). -/
@[inline] def depositQuoteHandler (_now : UInt64) : Handler 2 (Fin count) 9 SplitMergeView SplitMergeOut where
  targets := DslBranch.vec2 market position
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (position, posSpec true),
    (owner, { signer := true }),
    (quoteMint, { minSize := 82 })
  ]
  distinct := [(market, position)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 9) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.quoteMintOff) (.account quoteMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.quoteVaultOff) (.account quoteVault)) FErr.vaultMismatch
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    let amt ← Query.arg 1
    Query.check (amt > 0) FErr.badParams
    return ⟨amt, ← Query.byte quoteMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      ← Query.word market FutarchyMarket.endSlotOff,
      ← Query.word position TraderPosition.passQuoteOff,
      ← Query.word position TraderPosition.failQuoteOff,
      ← Query.word market FutarchyMarket.totalQuoteOff⟩
  compute := fun v slot => do
    Scalar.require (slot < v.endSlot) FErr.marketClosed
    let np ← Scalar.add v.posPass v.amount
    let nf ← Scalar.add v.posFail v.amount
    let nt ← Scalar.add v.mktTotal v.amount
    return ⟨np, nf, nt⟩
  fields := fun i _ _ out => DslBranch.vec2
    (Writes.put FutarchyMarket.totalQuoteOff out.newTotal Writes.nil)
    (Writes.put TraderPosition.passQuoteOff out.newPass <|
     Writes.put TraderPosition.failQuoteOff out.newFail Writes.nil) i
  event := fun v _ out => ⟨7, v.amount, out.newPass, out.newFail, out.newTotal⟩
  after := fun v _ out p => depositQuoteTransfer.run v out p

/-! ### Op 8 `MergeBase` -/

accounts MergeBase := realm, market, position, owner, dstBase, baseMint, baseVault, authority, tokenProgram

open MergeBase in
def mergeBaseTransfer : SplTransferCall (Fin count) SplitMergeView SplitMergeOut where
  tokProg := tokenProgram
  src := baseVault
  mint := baseMint
  dst := dstBase
  auth := .pda authority TAG_FUT_VAULT realm (fun v => v.bump)
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open MergeBase in
/-- Op 8. Data: `[8, amount : u64]` (9 bytes). -/
@[inline] def mergeBaseHandler (_now : UInt64) : Handler 2 (Fin count) 9 SplitMergeView SplitMergeOut where
  targets := DslBranch.vec2 market position
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (position, posSpec true),
    (owner, { signer := true }),
    (baseMint, { minSize := 82 })
  ]
  distinct := [(market, position), (dstBase, baseVault)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 9) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.baseMintOff) (.account baseMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.baseVaultOff) (.account baseVault)) FErr.vaultMismatch
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    let amt ← Query.arg 1
    Query.check (amt > 0) FErr.badParams
    return ⟨amt, ← Query.byte baseMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      ← Query.word market FutarchyMarket.endSlotOff,
      ← Query.word position TraderPosition.passBaseOff,
      ← Query.word position TraderPosition.failBaseOff,
      ← Query.word market FutarchyMarket.totalBaseOff⟩
  compute := fun v _ => do
    let np ← Scalar.sub v.posPass v.amount
    let nf ← Scalar.sub v.posFail v.amount
    let nt ← Scalar.sub v.mktTotal v.amount
    return ⟨np, nf, nt⟩
  fields := fun i _ _ out => DslBranch.vec2
    (Writes.put FutarchyMarket.totalBaseOff out.newTotal Writes.nil)
    (Writes.put TraderPosition.passBaseOff out.newPass <|
     Writes.put TraderPosition.failBaseOff out.newFail Writes.nil) i
  event := fun v _ out => ⟨8, v.amount, out.newPass, out.newFail, out.newTotal⟩
  after := fun v _ out p => mergeBaseTransfer.run v out p

/-! ### Op 9 `MergeQuote` -/

accounts MergeQuote := realm, market, position, owner, dstQuote, quoteMint, quoteVault, authority, tokenProgram

open MergeQuote in
def mergeQuoteTransfer : SplTransferCall (Fin count) SplitMergeView SplitMergeOut where
  tokProg := tokenProgram
  src := quoteVault
  mint := quoteMint
  dst := dstQuote
  auth := .pda authority TAG_FUT_VAULT realm (fun v => v.bump)
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open MergeQuote in
/-- Op 9. Data: `[9, amount : u64]` (9 bytes). -/
@[inline] def mergeQuoteHandler (_now : UInt64) : Handler 2 (Fin count) 9 SplitMergeView SplitMergeOut where
  targets := DslBranch.vec2 market position
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (position, posSpec true),
    (owner, { signer := true }),
    (quoteMint, { minSize := 82 })
  ]
  distinct := [(market, position), (dstQuote, quoteVault)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 9) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.quoteMintOff) (.account quoteMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.quoteVaultOff) (.account quoteVault)) FErr.vaultMismatch
    Query.check ((← Query.byte market FutarchyMarket.outcomeOff) == OUTCOME_OPEN) FErr.alreadyFinalized
    let amt ← Query.arg 1
    Query.check (amt > 0) FErr.badParams
    return ⟨amt, ← Query.byte quoteMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      ← Query.word market FutarchyMarket.endSlotOff,
      ← Query.word position TraderPosition.passQuoteOff,
      ← Query.word position TraderPosition.failQuoteOff,
      ← Query.word market FutarchyMarket.totalQuoteOff⟩
  compute := fun v _ => do
    let np ← Scalar.sub v.posPass v.amount
    let nf ← Scalar.sub v.posFail v.amount
    let nt ← Scalar.sub v.mktTotal v.amount
    return ⟨np, nf, nt⟩
  fields := fun i _ _ out => DslBranch.vec2
    (Writes.put FutarchyMarket.totalQuoteOff out.newTotal Writes.nil)
    (Writes.put TraderPosition.passQuoteOff out.newPass <|
     Writes.put TraderPosition.failQuoteOff out.newFail Writes.nil) i
  event := fun v _ out => ⟨9, v.amount, out.newPass, out.newFail, out.newTotal⟩
  after := fun v _ out p => mergeQuoteTransfer.run v out p

end Futarchy
