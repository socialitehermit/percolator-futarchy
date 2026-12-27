import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import Futarchy.Layout

/-!
# Futarchy.Impl.InitRealm (Op 0)

Opens a `FutarchyRealm` pinning:
- `baseMint` and `quoteMint`: distinct SPL Token mints with freeze authority revoked (and not wrapped SOL),
- `baseVault` and `quoteVault`: distinct initialized SPL Token accounts owned by canonical PDA `["futv", realm]`,
  with no delegate, no close authority, and not native wrapped SOL,
- `tradingPeriodSlots > 0` and `passThresholdBps <= 10000`.
-/
set_option autoImplicit false

namespace Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslPdaExt

accounts InitRealm := realm, baseMint, quoteMint, baseVault, quoteVault, authority

namespace InitRealm

/-- Canonical vault authority PDA `["futv", realm]`. -/
@[inline] def vaultAuthority : PdaCheck (Fin count) where
  tag := TAG_FUT_VAULT
  seed1 := .account realm
  account := authority
  err := FErr.pdaMismatch

/-- SPL Token mint, initialized, freeze authority revoked. -/
@[inline] def mintOk (m : Fin count) : Query (Fin count) 17 Unit := do
  requireKeyEqConst (.owner m) splTokenProgId FErr.mintMismatch
  Query.check ((← Query.byte m 45) == 1) FErr.mintMismatch
  Query.check ((← Query.tag m 46) == 0) FErr.mintMismatch

/-- Check account key is not wrapped SOL mint (`So11111111111111111111111111111111111111112`). -/
@[inline] def notNativeMint (m : Fin count) : Query (Fin count) 17 Unit := do
  let k ← readKey m
  Query.check (!(k.w0 == SPL_NATIVE_MINT_W0 && k.w1 == SPL_NATIVE_MINT_W1 &&
    k.w2 == SPL_NATIVE_MINT_W2 && k.w3 == SPL_NATIVE_MINT_W3)) FErr.mintMismatch

/-- An initialized SPL Token account of `m` owned by `authority`, no delegate, not native, no close authority. -/
@[inline] def vaultOk (v m : Fin count) : Query (Fin count) 17 Unit := do
  Query.check (← Query.same (.field v 0) (.account m)) FErr.vaultMismatch
  Query.check (← Query.same (.field v 32) (.account authority)) FErr.vaultMismatch
  Query.check ((← Query.tag v 72) == 0) FErr.vaultMismatch
  Query.check ((← Query.byte v 108) == 1) FErr.vaultMismatch
  Query.check ((← Query.tag v 109) == 0) FErr.vaultMismatch
  Query.check ((← Query.tag v 129) == 0) FErr.vaultMismatch

structure Terms where
  baseMint     : Pubkey
  quoteMint    : Pubkey
  baseVault    : Pubkey
  quoteVault   : Pubkey
  period       : UInt64
  thresholdBps : UInt64

/-- Op 0. Data: `[0, tradingPeriodSlots : u64, passThresholdBps : u64]` (17 bytes). -/
@[inline] def handler (signer : PdaSigner (Fin count)) (_now : UInt64) : Handler 1 (Fin count) 17 Terms Unit where
  targets := fun _ => realm
  specs := [
    (realm, {
      writable := true
      signer := true
      owner := .program
      minSize := FutarchyRealm.size
      exactSize := some FutarchyRealm.size
      tag := some (FutarchyRealm.magicOff, 0)
      errTag := Err.accountAlreadyInitialized }),
    (baseMint,   { minSize := 82, exactSize := some 82, errSize := FErr.mintMismatch }),
    (quoteMint,  { minSize := 82, exactSize := some 82, errSize := FErr.mintMismatch }),
    (baseVault,  { owner := .ownerOf baseMint,  minSize := 165, exactSize := some 165, errSize := FErr.vaultMismatch }),
    (quoteVault, { owner := .ownerOf quoteMint, minSize := 165, exactSize := some 165, errSize := FErr.vaultMismatch })
  ]
  distinct := [(baseMint, quoteMint), (baseVault, quoteVault)]
  errAlias := FErr.aliased
  read := do
    Query.check ((← Query.ixLen) == 17) Err.invalidInstructionData
    mintOk baseMint
    mintOk quoteMint
    notNativeMint baseMint
    notNativeMint quoteMint
    vaultOk baseVault baseMint
    vaultOk quoteVault quoteMint
    let period ← Query.arg 1
    let thresholdBps ← Query.arg 9
    Query.check (period > 0 && period <= MAX_TRADING_PERIOD) FErr.badParams
    Query.check (thresholdBps <= BPS_SCALE) FErr.badParams
    return ⟨← readKey baseMint, ← readKey quoteMint, ← readKey baseVault, ← readKey quoteVault,
      period, thresholdBps⟩
  compute := fun _ _ => Pure.pure ()
  fields := fun _ v _ _ =>
    Writes.put FutarchyRealm.magicOff (realmHeadWord signer.bump) <|
    putPubkey FutarchyRealm.baseMintOff v.baseMint <|
    putPubkey FutarchyRealm.quoteMintOff v.quoteMint <|
    putPubkey FutarchyRealm.baseVaultOff v.baseVault <|
    putPubkey FutarchyRealm.quoteVaultOff v.quoteVault <|
    Writes.put FutarchyRealm.tradingPeriodSlotsOff v.period <|
    Writes.put FutarchyRealm.passThresholdBpsOff v.thresholdBps <|
    Writes.put FutarchyRealm.nextProposalIdOff 0 Writes.nil
  event := fun v _ _ => ⟨0, v.period, v.thresholdBps, 0, 0⟩

end InitRealm
end Futarchy
