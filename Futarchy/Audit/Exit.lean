import Futarchy.Audit.History
import Futarchy.Impl.Decide
import Futarchy.Impl.Redeem

/-!
# Futarchy.Audit.Exit

Liveness audit specification for `futarchy_gov.so`: nobody's collateral gets stuck.
- `FinalizeLiveness`: once `slot >= endSlot` and `endSlot > startSlot`, `finalizeHandler.compute`
  always succeeds on any unseeded/half-seeded market, or on any fully seeded market whose
  cumulative TWAP stays inside `UInt64` bounds.
- `FinalizeBoundedWindowLiveness`: any market with `endSlot - startSlot ≤ MAX_TRADING_PERIOD`
  and clamped historical TWAP automatically satisfies those `UInt64` bounds.
- `TraderBaseExitLiveness` / `TraderQuoteExitLiveness` / `LpBaseExitLiveness` /
  `LpQuoteExitLiveness`: on any finalized market reached along `OnChainAlone`, the winning
  claim of any trader position or LP is covered by `market.total* ≤ vault.splAmount` on a
  non-freezable SPL Token vault owned solely by the canonical PDA `["futv", realm]`, and the
  corresponding `redeem*Handler.compute` succeeds without underflow.
-/
set_option autoImplicit false

namespace Futarchy.Audit
open LeanSVM LeanSVM.Verify Futarchy

/-- `finalizeHandler.compute` always succeeds once `slot >= endSlot`, `startSlot < endSlot`,
    `thresholdBps ≤ 10000`, and either any reserve is zero or the remaining TWAP accumulation
    fits in `UInt64` with `failAvg ≤ MAX_TWAP_PRICE`. -/
def FinalizeLiveness : Prop :=
  ∀ (v : FinalizeView) (slot : UInt64),
    v.endSlot.toNat ≤ slot.toNat →
    v.startSlot.toNat < v.endSlot.toNat →
    v.thresholdBps.toNat ≤ 10000 →
    ((v.passBase = 0 ∨ v.passQuote = 0 ∨ v.failBase = 0 ∨ v.failQuote = 0) ∨
     (v.lastTwapSlot.toNat ≤ v.endSlot.toNat ∧
      v.passTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat < 2 ^ 64 ∧
      v.failTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat < 2 ^ 64 ∧
      (v.failTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat) /
        (v.endSlot.toNat - v.startSlot.toNat) ≤ MAX_TWAP_PRICE.toNat)) →
    ∃ out, ((finalizeHandler slot).compute v slot).eval = .ok out

/-- If a market obeys `endSlot - startSlot ≤ MAX_TRADING_PERIOD`, `thresholdBps ≤ 10000`, and its
    accumulated TWAP is bounded by `(lastTwapSlot - startSlot) * MAX_TWAP_PRICE`,
    `finalizeHandler.compute` always succeeds regardless of reserve skew. -/
def FinalizeBoundedWindowLiveness : Prop :=
  ∀ (v : FinalizeView) (slot : UInt64),
    v.endSlot.toNat ≤ slot.toNat →
    v.startSlot.toNat < v.endSlot.toNat →
    v.thresholdBps.toNat ≤ 10000 →
    v.startSlot.toNat ≤ v.lastTwapSlot.toNat →
    v.lastTwapSlot.toNat ≤ v.endSlot.toNat →
    v.endSlot.toNat - v.startSlot.toNat ≤ MAX_TRADING_PERIOD.toNat →
    v.passTwapNum.toNat ≤ (v.lastTwapSlot.toNat - v.startSlot.toNat) * MAX_TWAP_PRICE.toNat →
    v.failTwapNum.toNat ≤ (v.lastTwapSlot.toNat - v.startSlot.toNat) * MAX_TWAP_PRICE.toNat →
    ∃ out, ((finalizeHandler slot).compute v slot).eval = .ok out

/-- Winning base claim of a trader position on a finalized market is backed 1:1 by a non-freezable
    PDA-owned vault, and `redeemBaseHandler.compute` succeeds without underflow. -/
def TraderBaseExitLiveness : Prop :=
  ∀ (dep : Deployment) (c : Chain) (mktKey posKey : Pubkey) (headFirst : UInt64) (dec bump : UInt8),
    OnChainAlone dep c →
    IsMarket c dep.progId mktKey →
    IsPosition c dep.progId posKey →
    (posAt c posKey).market = mktKey →
    let m := marketAt c mktKey
    let r := realmAt c m.realm
    let p := posAt c posKey
    let bv := c.acctOrEmpty r.baseVault
    let winAmt := if m.outcome = OUTCOME_PASS then p.passBase else p.failBase
    (m.outcome = OUTCOME_PASS ∨ m.outcome = OUTCOME_FAIL) →
    (∃ authority, AtCanonical (vaultSeeds m.realm) dep.progId authority ∧ OnlyFor bv r.baseMint authority) ∧
    NobodyCanFreeze (c.acctOrEmpty r.baseMint) ∧
    winAmt.toNat ≤ m.totalBase.toNat ∧
    m.totalBase.toNat ≤ bv.splAmount.toNat ∧
    ∃ out : RedeemOut,
      ((redeemBaseHandler c.slot).compute ⟨headFirst, dec, bump, winAmt, m.totalBase⟩ c.slot).eval = .ok out ∧
      out.newTotal.toNat = m.totalBase.toNat - winAmt.toNat

/-- Winning quote claim of a trader position on a finalized market is backed 1:1 by a non-freezable
    PDA-owned vault, and `redeemQuoteHandler.compute` succeeds without underflow. -/
def TraderQuoteExitLiveness : Prop :=
  ∀ (dep : Deployment) (c : Chain) (mktKey posKey : Pubkey) (headFirst : UInt64) (dec bump : UInt8),
    OnChainAlone dep c →
    IsMarket c dep.progId mktKey →
    IsPosition c dep.progId posKey →
    (posAt c posKey).market = mktKey →
    let m := marketAt c mktKey
    let r := realmAt c m.realm
    let p := posAt c posKey
    let qv := c.acctOrEmpty r.quoteVault
    let winAmt := if m.outcome = OUTCOME_PASS then p.passQuote else p.failQuote
    (m.outcome = OUTCOME_PASS ∨ m.outcome = OUTCOME_FAIL) →
    (∃ authority, AtCanonical (vaultSeeds m.realm) dep.progId authority ∧ OnlyFor qv r.quoteMint authority) ∧
    NobodyCanFreeze (c.acctOrEmpty r.quoteMint) ∧
    winAmt.toNat ≤ m.totalQuote.toNat ∧
    m.totalQuote.toNat ≤ qv.splAmount.toNat ∧
    ∃ out : RedeemOut,
      ((redeemQuoteHandler c.slot).compute ⟨headFirst, dec, bump, winAmt, m.totalQuote⟩ c.slot).eval = .ok out ∧
      out.newTotal.toNat = m.totalQuote.toNat - winAmt.toNat

/-- Winning base reserve of the LP on a finalized market is backed 1:1 by a non-freezable
    PDA-owned vault, and `redeemLpBaseHandler.compute` succeeds without underflow. -/
def LpBaseExitLiveness : Prop :=
  ∀ (dep : Deployment) (c : Chain) (mktKey : Pubkey) (headFirst : UInt64) (settled dec bump : UInt8),
    OnChainAlone dep c →
    IsMarket c dep.progId mktKey →
    let m := marketAt c mktKey
    let r := realmAt c m.realm
    let bv := c.acctOrEmpty r.baseVault
    let winAmt := if m.outcome = OUTCOME_PASS then m.passBase else m.failBase
    (m.outcome = OUTCOME_PASS ∨ m.outcome = OUTCOME_FAIL) →
    (∃ authority, AtCanonical (vaultSeeds m.realm) dep.progId authority ∧ OnlyFor bv r.baseMint authority) ∧
    NobodyCanFreeze (c.acctOrEmpty r.baseMint) ∧
    winAmt.toNat ≤ m.totalBase.toNat ∧
    m.totalBase.toNat ≤ bv.splAmount.toNat ∧
    ∃ out : RedeemOut,
      ((redeemLpBaseHandler c.slot).compute ⟨headFirst, settled, dec, bump, winAmt, m.totalBase⟩ c.slot).eval = .ok out ∧
      out.newTotal.toNat = m.totalBase.toNat - winAmt.toNat

/-- Winning quote reserve of the LP on a finalized market is backed 1:1 by a non-freezable
    PDA-owned vault, and `redeemLpQuoteHandler.compute` succeeds without underflow. -/
def LpQuoteExitLiveness : Prop :=
  ∀ (dep : Deployment) (c : Chain) (mktKey : Pubkey) (headFirst : UInt64) (settled dec bump : UInt8),
    OnChainAlone dep c →
    IsMarket c dep.progId mktKey →
    let m := marketAt c mktKey
    let r := realmAt c m.realm
    let qv := c.acctOrEmpty r.quoteVault
    let winAmt := if m.outcome = OUTCOME_PASS then m.passQuote else m.failQuote
    (m.outcome = OUTCOME_PASS ∨ m.outcome = OUTCOME_FAIL) →
    (∃ authority, AtCanonical (vaultSeeds m.realm) dep.progId authority ∧ OnlyFor qv r.quoteMint authority) ∧
    NobodyCanFreeze (c.acctOrEmpty r.quoteMint) ∧
    winAmt.toNat ≤ m.totalQuote.toNat ∧
    m.totalQuote.toNat ≤ qv.splAmount.toNat ∧
    ∃ out : RedeemOut,
      ((redeemLpQuoteHandler c.slot).compute ⟨headFirst, settled, dec, bump, winAmt, m.totalQuote⟩ c.slot).eval = .ok out ∧
      out.newTotal.toNat = m.totalQuote.toNat - winAmt.toNat

def ExitPromises : Prop :=
  FinalizeLiveness ∧
  FinalizeBoundedWindowLiveness ∧
  TraderBaseExitLiveness ∧
  TraderQuoteExitLiveness ∧
  LpBaseExitLiveness ∧
  LpQuoteExitLiveness

end Futarchy.Audit
