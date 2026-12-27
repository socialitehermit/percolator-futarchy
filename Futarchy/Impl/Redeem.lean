import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslPubkeyQuery
import Futarchy.Layout

/-!
# Futarchy.Impl.Redeem (Ops 14, 15, 16, 17)

1:1 post-settlement redemption of winning conditional collateral:
- Op 14 `RedeemBase`: trader redeems winning base (`passBase` if `outcome = 1`, `failBase` if `outcome = 2`).
- Op 15 `RedeemQuote`: trader redeems winning quote.
- Op 16 `RedeemLpBase`: `market.lpOwner` redeems winning pool base reserve.
- Op 17 `RedeemLpQuote`: `market.lpOwner` redeems winning pool quote reserve.

Each handler zeroes both Pass and Fail balances for that side, marks the claimed flag, subtracts
the winning claim from `market.total*`, and executes 1 PDA-signed SPL `TransferChecked` CPI.
-/
set_option autoImplicit false

namespace Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPubkeyQuery

structure RedeemView where
  headFirst : UInt64
  decimals  : UInt8
  bump      : UInt8
  winAmt    : UInt64
  mktTotal  : UInt64

structure RedeemOut where
  newTotal : UInt64

/-! ### Op 14 `RedeemBase` -/

accounts RedeemBase := realm, market, position, owner, dstBase, baseMint, baseVault, authority, tokenProgram

open RedeemBase in
def redeemBaseTransfer : SplTransferCall (Fin count) RedeemView RedeemOut where
  tokProg := tokenProgram
  src := baseVault
  mint := baseMint
  dst := dstBase
  auth := .pda authority TAG_FUT_VAULT realm (fun v => v.bump)
  amount := fun v _ => v.winAmt
  decimals := fun v => v.decimals
  programs := .classic

open RedeemBase in
/-- Op 14. Data: `[14]` (1 byte). -/
@[inline] def redeemBaseHandler (_now : UInt64) : Handler 2 (Fin count) 1 RedeemView RedeemOut where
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
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.baseMintOff) (.account baseMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.baseVaultOff) (.account baseVault)) FErr.vaultMismatch
    let outcome ← Query.byte market FutarchyMarket.outcomeOff
    Query.check (outcome == OUTCOME_PASS || outcome == OUTCOME_FAIL) FErr.marketOpen
    Query.check ((← Query.byte position TraderPosition.claimedBaseOff) == 0) FErr.alreadyClaimed
    let pb ← Query.word position TraderPosition.passBaseOff
    let fb ← Query.word position TraderPosition.failBaseOff
    let winAmt := if outcome == OUTCOME_PASS then pb else fb
    Query.check (winAmt > 0) FErr.insufficient
    return ⟨← Query.word position TraderPosition.magicOff,
      ← Query.byte baseMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      winAmt, ← Query.word market FutarchyMarket.totalBaseOff⟩
  compute := fun v _ => do
    let nt ← Scalar.sub v.mktTotal v.winAmt
    return ⟨nt⟩
  fields := fun i v _ out => DslBranch.vec2
    (Writes.put FutarchyMarket.totalBaseOff out.newTotal Writes.nil)
    (Writes.put TraderPosition.magicOff (setByte4 v.headFirst 1) <|
     Writes.put TraderPosition.passBaseOff 0 <|
     Writes.put TraderPosition.failBaseOff 0 Writes.nil) i
  event := fun v _ out => ⟨14, v.winAmt, out.newTotal, 0, 0⟩
  after := fun v _ out p => redeemBaseTransfer.run v out p

/-! ### Op 15 `RedeemQuote` -/

accounts RedeemQuote := realm, market, position, owner, dstQuote, quoteMint, quoteVault, authority, tokenProgram

open RedeemQuote in
def redeemQuoteTransfer : SplTransferCall (Fin count) RedeemView RedeemOut where
  tokProg := tokenProgram
  src := quoteVault
  mint := quoteMint
  dst := dstQuote
  auth := .pda authority TAG_FUT_VAULT realm (fun v => v.bump)
  amount := fun v _ => v.winAmt
  decimals := fun v => v.decimals
  programs := .classic

open RedeemQuote in
/-- Op 15. Data: `[15]` (1 byte). -/
@[inline] def redeemQuoteHandler (_now : UInt64) : Handler 2 (Fin count) 1 RedeemView RedeemOut where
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
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field position TraderPosition.marketOff) (.account market)) FErr.marketMismatch
    Query.check (← Query.same (.field position TraderPosition.ownerOff) (.account owner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.quoteMintOff) (.account quoteMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.quoteVaultOff) (.account quoteVault)) FErr.vaultMismatch
    let outcome ← Query.byte market FutarchyMarket.outcomeOff
    Query.check (outcome == OUTCOME_PASS || outcome == OUTCOME_FAIL) FErr.marketOpen
    Query.check ((← Query.byte position TraderPosition.claimedQuoteOff) == 0) FErr.alreadyClaimed
    let pq ← Query.word position TraderPosition.passQuoteOff
    let fq ← Query.word position TraderPosition.failQuoteOff
    let winAmt := if outcome == OUTCOME_PASS then pq else fq
    Query.check (winAmt > 0) FErr.insufficient
    return ⟨← Query.word position TraderPosition.magicOff,
      ← Query.byte quoteMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      winAmt, ← Query.word market FutarchyMarket.totalQuoteOff⟩
  compute := fun v _ => do
    let nt ← Scalar.sub v.mktTotal v.winAmt
    return ⟨nt⟩
  fields := fun i v _ out => DslBranch.vec2
    (Writes.put FutarchyMarket.totalQuoteOff out.newTotal Writes.nil)
    (Writes.put TraderPosition.magicOff (setByte5 v.headFirst 1) <|
     Writes.put TraderPosition.passQuoteOff 0 <|
     Writes.put TraderPosition.failQuoteOff 0 Writes.nil) i
  event := fun v _ out => ⟨15, v.winAmt, out.newTotal, 0, 0⟩
  after := fun v _ out p => redeemQuoteTransfer.run v out p

/-! ### Op 16 `RedeemLpBase` -/

accounts RedeemLpBase := realm, market, lpOwner, dstBase, baseMint, baseVault, authority, tokenProgram

structure RedeemLpView where
  headFirst : UInt64
  lpSettled : UInt8
  decimals  : UInt8
  bump      : UInt8
  winAmt    : UInt64
  mktTotal  : UInt64

open RedeemLpBase in
def redeemLpBaseTransfer : SplTransferCall (Fin count) RedeemLpView RedeemOut where
  tokProg := tokenProgram
  src := baseVault
  mint := baseMint
  dst := dstBase
  auth := .pda authority TAG_FUT_VAULT realm (fun v => v.bump)
  amount := fun v _ => v.winAmt
  decimals := fun v => v.decimals
  programs := .classic

open RedeemLpBase in
/-- Op 16. Data: `[16]` (1 byte). -/
@[inline] def redeemLpBaseHandler (_now : UInt64) : Handler 1 (Fin count) 1 RedeemLpView RedeemOut where
  targets := fun _ => market
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (lpOwner, { signer := true }),
    (baseMint, { minSize := 82 })
  ]
  distinct := [(dstBase, baseVault)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field market FutarchyMarket.lpOwnerOff) (.account lpOwner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.baseMintOff) (.account baseMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.baseVaultOff) (.account baseVault)) FErr.vaultMismatch
    let outcome ← Query.byte market FutarchyMarket.outcomeOff
    Query.check (outcome == OUTCOME_PASS || outcome == OUTCOME_FAIL) FErr.marketOpen
    let settled ← Query.byte market FutarchyMarket.lpSettledOff
    Query.check ((settled &&& LP_BASE_CLAIMED) == 0) FErr.alreadyClaimed
    let pb ← Query.word market FutarchyMarket.passBaseOff
    let fb ← Query.word market FutarchyMarket.failBaseOff
    let winAmt := if outcome == OUTCOME_PASS then pb else fb
    Query.check (winAmt > 0) FErr.insufficient
    return ⟨← Query.word market FutarchyMarket.magicOff, settled,
      ← Query.byte baseMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      winAmt, ← Query.word market FutarchyMarket.totalBaseOff⟩
  compute := fun v _ => do
    let nt ← Scalar.sub v.mktTotal v.winAmt
    return ⟨nt⟩
  fields := fun _ v _ out =>
    Writes.put FutarchyMarket.magicOff (setByte5 v.headFirst (v.lpSettled ||| LP_BASE_CLAIMED)) <|
    Writes.put FutarchyMarket.passBaseOff 0 <|
    Writes.put FutarchyMarket.failBaseOff 0 <|
    Writes.put FutarchyMarket.totalBaseOff out.newTotal Writes.nil
  event := fun v _ out => ⟨16, v.winAmt, out.newTotal, 0, 0⟩
  after := fun v _ out p => redeemLpBaseTransfer.run v out p

/-! ### Op 17 `RedeemLpQuote` -/

accounts RedeemLpQuote := realm, market, lpOwner, dstQuote, quoteMint, quoteVault, authority, tokenProgram

open RedeemLpQuote in
def redeemLpQuoteTransfer : SplTransferCall (Fin count) RedeemLpView RedeemOut where
  tokProg := tokenProgram
  src := quoteVault
  mint := quoteMint
  dst := dstQuote
  auth := .pda authority TAG_FUT_VAULT realm (fun v => v.bump)
  amount := fun v _ => v.winAmt
  decimals := fun v => v.decimals
  programs := .classic

open RedeemLpQuote in
/-- Op 17. Data: `[17]` (1 byte). -/
@[inline] def redeemLpQuoteHandler (_now : UInt64) : Handler 1 (Fin count) 1 RedeemLpView RedeemOut where
  targets := fun _ => market
  specs := [
    (realm, realmSpec),
    (market, marketSpec true),
    (lpOwner, { signer := true }),
    (quoteMint, { minSize := 82 })
  ]
  distinct := [(dstQuote, quoteVault)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    Query.check (← Query.same (.field market FutarchyMarket.realmOff) (.account realm)) FErr.realmMismatch
    Query.check (← Query.same (.field market FutarchyMarket.lpOwnerOff) (.account lpOwner)) FErr.notOwner
    Query.check (← Query.same (.field realm FutarchyRealm.quoteMintOff) (.account quoteMint)) FErr.mintMismatch
    Query.check (← Query.same (.field realm FutarchyRealm.quoteVaultOff) (.account quoteVault)) FErr.vaultMismatch
    let outcome ← Query.byte market FutarchyMarket.outcomeOff
    Query.check (outcome == OUTCOME_PASS || outcome == OUTCOME_FAIL) FErr.marketOpen
    let settled ← Query.byte market FutarchyMarket.lpSettledOff
    Query.check ((settled &&& LP_QUOTE_CLAIMED) == 0) FErr.alreadyClaimed
    let pq ← Query.word market FutarchyMarket.passQuoteOff
    let fq ← Query.word market FutarchyMarket.failQuoteOff
    let winAmt := if outcome == OUTCOME_PASS then pq else fq
    Query.check (winAmt > 0) FErr.insufficient
    return ⟨← Query.word market FutarchyMarket.magicOff, settled,
      ← Query.byte quoteMint 44, ← Query.byte realm FutarchyRealm.vaultAuthBumpOff,
      winAmt, ← Query.word market FutarchyMarket.totalQuoteOff⟩
  compute := fun v _ => do
    let nt ← Scalar.sub v.mktTotal v.winAmt
    return ⟨nt⟩
  fields := fun _ v _ out =>
    Writes.put FutarchyMarket.magicOff (setByte5 v.headFirst (v.lpSettled ||| LP_QUOTE_CLAIMED)) <|
    Writes.put FutarchyMarket.passQuoteOff 0 <|
    Writes.put FutarchyMarket.failQuoteOff 0 <|
    Writes.put FutarchyMarket.totalQuoteOff out.newTotal Writes.nil
  event := fun v _ out => ⟨17, v.winAmt, out.newTotal, 0, 0⟩
  after := fun v _ out p => redeemLpQuoteTransfer.run v out p

end Futarchy
