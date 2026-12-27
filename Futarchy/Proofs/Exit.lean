import Futarchy.Audit.Exit
import Futarchy.Proofs.DecisionProofs
import Futarchy.Proofs.HistoryVault

/-!
# Futarchy.Proofs.Exit

Machine-checked proofs of `Futarchy.Audit.ExitPromises`:
- `finalizeLiveness`: unseeded/half-seeded markets and TWAP-bounded seeded markets always finalize.
- `finalizeBoundedWindowLiveness`: any window `≤ MAX_TRADING_PERIOD` satisfies the TWAP bound.
- `traderBaseExitLiveness`, `traderQuoteExitLiveness`, `lpBaseExitLiveness`, `lpQuoteExitLiveness`:
  on any finalized market reached along `OnChainAlone`, every trader and LP winning claim is
  backed 1:1 by a non-freezable PDA-owned vault and `redeem*Handler.compute` never underflows.

Zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/
set_option autoImplicit false

namespace Futarchy.Proofs.Exit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Futarchy Futarchy.Audit Futarchy.Proofs Futarchy.Proofs.History

private theorem scalar_bind_ok {α β : Type} (m : Scalar α) (f : α → Scalar β) (b : β) :
    (m >>= f).eval = .ok b ↔ ∃ a, m.eval = .ok a ∧ (f a).eval = .ok b := by
  show (m.eval >>= fun a => (f a).eval) = .ok b ↔ _
  cases m.eval with
  | error _ => simp [Bind.bind, Except.bind]
  | ok _ => simp [Bind.bind, Except.bind]

private theorem scalar_pure_ok {α : Type} (a b : α) :
    (Pure.pure a : Scalar α).eval = .ok b ↔ b = a := by
  change Except.ok a = Except.ok b ↔ b = a
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

private theorem scalar_sub_ok (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (Scalar.sub a b).eval = .ok (a - b) ∧ (a - b).toNat = a.toNat - b.toNat := by
  constructor
  · change (if b.toNat ≤ a.toNat then Except.ok (a - b) else Except.error _) = .ok (a - b)
    simp [h]
  · exact UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

private theorem scalar_add_ok (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (Scalar.add a b).eval = .ok (a + b) ∧ (a + b).toNat = a.toNat + b.toNat := by
  constructor
  · change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok (a + b)
    simp [h]
  · rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem scalar_mul1_ok (dt p : UInt64) (h : dt.toNat * p.toNat < 2 ^ 64) :
    ∃ r : UInt64, (Scalar.mulDiv dt p 1).eval = .ok r ∧ r.toNat = dt.toNat * p.toNat := by
  have h1 : (1 : UInt64) ≠ 0 := by decide
  have hdiv : (dt.toNat * p.toNat) / (1 : UInt64).toNat = dt.toNat * p.toNat := Nat.div_one _
  let r : UInt64 := UInt64.ofNat ((dt.toNat * p.toNat) / (1 : UInt64).toNat)
  refine ⟨r, ?_, ?_⟩
  · change (if (1 : UInt64) ≠ 0 ∧ (dt.toNat * p.toNat) / (1 : UInt64).toNat < 2 ^ 64 then
      Except.ok r else Except.error _) = .ok r
    rw [hdiv]; simp [h1, h]
  · show (UInt64.ofNat ((dt.toNat * p.toNat) / (1 : UInt64).toNat)).toNat = dt.toNat * p.toNat
    rw [UInt64.toNat_ofNat', hdiv, Nat.mod_eq_of_lt h]

private theorem passWinsU64_succeeds (passAvg failAvg thresholdBps : UInt64)
    (hThr : thresholdBps.toNat ≤ 10000)
    (hFail : failAvg.toNat ≤ MAX_TWAP_PRICE.toNat) :
    ∃ b : Bool, (passWinsU64 passAvg failAvg thresholdBps).eval = .ok b := by
  unfold passWinsU64
  have hMultLt : BPS_SCALE.toNat + thresholdBps.toNat < 2 ^ 64 := by
    change 10000 + thresholdBps.toNat < 2 ^ 64; omega
  obtain ⟨hMultOk, hMultNat⟩ := scalar_add_ok BPS_SCALE thresholdBps hMultLt
  have hReqLt : (failAvg.toNat * (BPS_SCALE + thresholdBps).toNat) / BPS_SCALE.toNat < 2 ^ 64 := by
    have h1 : failAvg.toNat * (BPS_SCALE + thresholdBps).toNat ≤ MAX_TWAP_PRICE.toNat * 20000 := by
      rw [hMultNat]
      have hBps : BPS_SCALE.toNat = 10000 := rfl
      exact Nat.mul_le_mul hFail (by omega)
    have h2 : (MAX_TWAP_PRICE.toNat * 20000) / 10000 < 2 ^ 64 := by decide
    have hBps : BPS_SCALE.toNat = 10000 := rfl
    rw [hBps]
    exact Nat.lt_of_le_of_lt (Nat.div_le_div_right h1) h2
  have hBpsNe : BPS_SCALE ≠ 0 := by decide
  let req : UInt64 := UInt64.ofNat ((failAvg.toNat * (BPS_SCALE + thresholdBps).toNat) / BPS_SCALE.toNat)
  have hReqOk : (Scalar.mulDiv failAvg (BPS_SCALE + thresholdBps) BPS_SCALE).eval = .ok req := by
    change (if BPS_SCALE ≠ 0 ∧ (failAvg.toNat * (BPS_SCALE + thresholdBps).toNat) / BPS_SCALE.toNat < 2 ^ 64 then
      Except.ok req else Except.error _) = .ok req
    exact ite_eq_left ⟨hBpsNe, hReqLt⟩
  refine ⟨decide (passAvg > req), ?_⟩
  rw [scalar_bind_ok]; refine ⟨BPS_SCALE + thresholdBps, hMultOk, ?_⟩
  rw [scalar_bind_ok]; refine ⟨req, hReqOk, ?_⟩
  exact (scalar_pure_ok _ _).mpr rfl

/-- Note: for `passWinsU64` to never overflow, `thresholdBps` must satisfy `thresholdBps ≤ 10000`
    and `failAvg ≤ MAX_TWAP_PRICE` (both enforced by `InitRealm` and `clampedSpotPrice` when
    historical TWAP obeys the window bound). -/
theorem finalize_liveness_checked (v : FinalizeView) (slot : UInt64)
    (hSlot : v.endSlot.toNat ≤ slot.toNat)
    (hWin : v.startSlot.toNat < v.endSlot.toNat)
    (hThr : v.thresholdBps.toNat ≤ 10000)
    (hState :
      (v.passBase = 0 ∨ v.passQuote = 0 ∨ v.failBase = 0 ∨ v.failQuote = 0) ∨
      (v.lastTwapSlot.toNat ≤ v.endSlot.toNat ∧
       v.passTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat < 2 ^ 64 ∧
       v.failTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat < 2 ^ 64 ∧
       (v.failTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat) /
         (v.endSlot.toNat - v.startSlot.toNat) ≤ MAX_TWAP_PRICE.toNat)) :
    ∃ out, ((finalizeHandler slot).compute v slot).eval = .ok out := by
  rcases hState with hHalf | ⟨hLast, hPassLt, hFailLt, hFailAvg⟩
  · exact ⟨⟨0, 0, 0, 0, 0, false⟩, finalize_unseeded_fails v slot hSlot hWin hHalf⟩
  · dsimp only [finalizeHandler]
    by_cases hUnseeded : v.passBase = 0 ∨ v.passQuote = 0 ∨ v.failBase = 0 ∨ v.failQuote = 0
    · exact ⟨⟨0, 0, 0, 0, 0, false⟩, finalize_unseeded_fails v slot hSlot hWin hUnseeded⟩
    · have hpb : 0 < v.passBase.toNat := by
        have hne : v.passBase ≠ 0 := fun z => hUnseeded (.inl z)
        exact Nat.pos_of_ne_zero fun z => hne (UInt64.toNat_inj.mp z)
      have hfb : 0 < v.failBase.toNat := by
        have hne : v.failBase ≠ 0 := fun z => hUnseeded (.inr (.inr (.inl z)))
        exact Nat.pos_of_ne_zero fun z => hne (UInt64.toNat_inj.mp z)
      have hOrFalse : (v.passBase == 0 || v.passQuote == 0 || v.failBase == 0 || v.failQuote == 0) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨⟨fun z => hUnseeded (.inl z), fun z => hUnseeded (.inr (.inl z))⟩,
          fun z => hUnseeded (.inr (.inr (.inl z)))⟩, fun z => hUnseeded (.inr (.inr (.inr z)))⟩
      have hReqSlot : (Scalar.require (decide (slot ≥ v.endSlot)) FErr.marketOpen).eval = .ok () := by
        change (if decide (slot ≥ v.endSlot) = true then Except.ok () else Except.error _) = .ok ()
        simp [UInt64.le_iff_toNat_le, hSlot]
      obtain ⟨hWinOk, hWinNat⟩ := scalar_sub_ok v.endSlot v.startSlot (Nat.le_of_lt hWin)
      have hWinPos : 0 < (v.endSlot - v.startSlot).toNat := by rw [hWinNat]; omega
      have hReqWin : (Scalar.require (decide (v.endSlot - v.startSlot > 0)) FErr.badParams).eval = .ok () := by
        change (if decide (v.endSlot - v.startSlot > 0) = true then Except.ok () else Except.error _) = .ok ()
        simp [UInt64.lt_iff_toNat_lt, hWinPos]
      obtain ⟨hDtOk, hDtNat⟩ := scalar_sub_ok v.endSlot v.lastTwapSlot hLast
      obtain ⟨pp, hPpOk, hPpLe⟩ := clampedSpotPrice_le_max v.passBase v.passQuote hpb
      obtain ⟨fp, hFpOk, hFpLe⟩ := clampedSpotPrice_le_max v.failBase v.failQuote hfb
      have hMulP : (v.endSlot - v.lastTwapSlot).toNat * pp.toNat < 2 ^ 64 := by
        rw [hDtNat]
        have hle := Nat.mul_le_mul_left (v.endSlot.toNat - v.lastTwapSlot.toNat) hPpLe
        omega
      have hMulF : (v.endSlot - v.lastTwapSlot).toNat * fp.toNat < 2 ^ 64 := by
        rw [hDtNat]
        have hle := Nat.mul_le_mul_left (v.endSlot.toNat - v.lastTwapSlot.toNat) hFpLe
        omega
      obtain ⟨pAdd, hPAddOk, hPAddNat⟩ := scalar_mul1_ok (v.endSlot - v.lastTwapSlot) pp hMulP
      obtain ⟨fAdd, hFAddOk, hFAddNat⟩ := scalar_mul1_ok (v.endSlot - v.lastTwapSlot) fp hMulF
      have hSumP : v.passTwapNum.toNat + pAdd.toNat < 2 ^ 64 := by
        rw [hPAddNat, hDtNat]
        have hle := Nat.mul_le_mul_left (v.endSlot.toNat - v.lastTwapSlot.toNat) hPpLe
        omega
      have hSumF : v.failTwapNum.toNat + fAdd.toNat < 2 ^ 64 := by
        rw [hFAddNat, hDtNat]
        have hle := Nat.mul_le_mul_left (v.endSlot.toNat - v.lastTwapSlot.toNat) hFpLe
        omega
      obtain ⟨hTwPOk, _⟩ := scalar_add_ok v.passTwapNum pAdd hSumP
      obtain ⟨hTwFOk, hTwFNat⟩ := scalar_add_ok v.failTwapNum fAdd hSumF
      have hFailAvgLe : ((v.failTwapNum + fAdd) / (v.endSlot - v.startSlot)).toNat ≤ MAX_TWAP_PRICE.toNat := by
        rw [UInt64.toNat_div, hTwFNat, hWinNat, hFAddNat, hDtNat]
        have hle := Nat.mul_le_mul_left (v.endSlot.toNat - v.lastTwapSlot.toNat) hFpLe
        exact Nat.le_trans (Nat.div_le_div_right (Nat.add_le_add_left hle _)) hFailAvg
      obtain ⟨wins, hWinsOk⟩ := passWinsU64_succeeds
        ((v.passTwapNum + pAdd) / (v.endSlot - v.startSlot))
        ((v.failTwapNum + fAdd) / (v.endSlot - v.startSlot))
        v.thresholdBps hThr hFailAvgLe
      refine ⟨⟨v.passTwapNum + pAdd, v.failTwapNum + fAdd, v.endSlot - v.startSlot,
        (v.passTwapNum + pAdd) / (v.endSlot - v.startSlot),
        (v.failTwapNum + fAdd) / (v.endSlot - v.startSlot), wins⟩, ?_⟩
      rw [scalar_bind_ok]; refine ⟨(), hReqSlot, ?_⟩
      rw [scalar_bind_ok]; refine ⟨v.endSlot - v.startSlot, hWinOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨(), hReqWin, ?_⟩
      simp only [hOrFalse, Bool.false_eq_true, ↓reduceIte]
      rw [scalar_bind_ok]; refine ⟨v.endSlot - v.lastTwapSlot, hDtOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨pp, hPpOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨fp, hFpOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨pAdd, hPAddOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨fAdd, hFAddOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨v.passTwapNum + pAdd, hTwPOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨v.failTwapNum + fAdd, hTwFOk, ?_⟩
      rw [scalar_bind_ok]; refine ⟨wins, hWinsOk, ?_⟩
      exact (scalar_pure_ok _ _).mpr rfl

/-- Bounded-window `FinalizeMarket` liveness: any valid window `≤ MAX_TRADING_PERIOD` with
    `thresholdBps ≤ 10000` and clamped historical TWAP always finalizes cleanly. -/
theorem finalize_bounded_window_liveness (v : FinalizeView) (slot : UInt64)
    (hSlot : v.endSlot.toNat ≤ slot.toNat)
    (hWin : v.startSlot.toNat < v.endSlot.toNat)
    (hThr : v.thresholdBps.toNat ≤ 10000)
    (hStartLast : v.startSlot.toNat ≤ v.lastTwapSlot.toNat)
    (hLastEnd : v.lastTwapSlot.toNat ≤ v.endSlot.toNat)
    (hPeriod : v.endSlot.toNat - v.startSlot.toNat ≤ MAX_TRADING_PERIOD.toNat)
    (hPassHist : v.passTwapNum.toNat ≤ (v.lastTwapSlot.toNat - v.startSlot.toNat) * MAX_TWAP_PRICE.toNat)
    (hFailHist : v.failTwapNum.toNat ≤ (v.lastTwapSlot.toNat - v.startSlot.toNat) * MAX_TWAP_PRICE.toNat) :
    ∃ out, ((finalizeHandler slot).compute v slot).eval = .ok out := by
  have hTotalEq :
      (v.lastTwapSlot.toNat - v.startSlot.toNat) * MAX_TWAP_PRICE.toNat +
      (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat =
      (v.endSlot.toNat - v.startSlot.toNat) * MAX_TWAP_PRICE.toNat := by
    rw [← Nat.add_mul]; congr 1; omega
  have hWinLt : (v.endSlot.toNat - v.startSlot.toNat) * MAX_TWAP_PRICE.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hPeriod) (by decide)
  have hPassLt : v.passTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat < 2 ^ 64 := by
    omega
  have hFailLt : v.failTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat < 2 ^ 64 := by
    omega
  have hFailAvg :
      (v.failTwapNum.toNat + (v.endSlot.toNat - v.lastTwapSlot.toNat) * MAX_TWAP_PRICE.toNat) /
        (v.endSlot.toNat - v.startSlot.toNat) ≤ MAX_TWAP_PRICE.toNat := by
    apply Nat.div_le_of_le_mul
    omega
  exact finalize_liveness_checked v slot hSlot hWin hThr (.inr ⟨hLastEnd, hPassLt, hFailLt, hFailAvg⟩)

theorem traderBaseExitLiveness : TraderBaseExitLiveness := by
  intro dep c mktKey posKey headFirst dec bump on isMkt isPos inMkt
  dsimp only
  intro settled
  obtain ⟨_, ⟨auth, addr, ob, _⟩, nfb, _, covB, _, claims⟩ :=
    theVaultsHoldEveryClaim dep c mktKey on isMkt
  have cPos := claims [posKey] (by simp) (fun k hk => by
    simp only [List.mem_singleton] at hk; subst hk; exact ⟨isPos, inMkt⟩)
  have hWinLe : (if (marketAt c mktKey).outcome = OUTCOME_PASS
      then (posAt c posKey).passBase else (posAt c posKey).failBase).toNat ≤ (marketAt c mktKey).totalBase.toNat := by
    rcases settled with hP | hF
    · have h := (cPos.2.1 hP).1; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_left hP]; omega
    · have h := (cPos.2.2 hF).1; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_right (by rw [hF]; decide)]; omega
  obtain ⟨hSubOk, hSubNat⟩ := scalar_sub_ok (marketAt c mktKey).totalBase
    (if (marketAt c mktKey).outcome = OUTCOME_PASS then (posAt c posKey).passBase else (posAt c posKey).failBase) hWinLe
  refine ⟨⟨auth, addr, ob⟩, nfb, hWinLe, covB, ⟨⟨_⟩, ?_, hSubNat⟩⟩
  dsimp only [redeemBaseHandler]
  rw [scalar_bind_ok]; exact ⟨_, hSubOk, (scalar_pure_ok _ _).mpr rfl⟩

theorem traderQuoteExitLiveness : TraderQuoteExitLiveness := by
  intro dep c mktKey posKey headFirst dec bump on isMkt isPos inMkt
  dsimp only
  intro settled
  obtain ⟨_, ⟨auth, addr, _, oq⟩, _, nfq, _, covQ, claims⟩ :=
    theVaultsHoldEveryClaim dep c mktKey on isMkt
  have cPos := claims [posKey] (by simp) (fun k hk => by
    simp only [List.mem_singleton] at hk; subst hk; exact ⟨isPos, inMkt⟩)
  have hWinLe : (if (marketAt c mktKey).outcome = OUTCOME_PASS
      then (posAt c posKey).passQuote else (posAt c posKey).failQuote).toNat ≤ (marketAt c mktKey).totalQuote.toNat := by
    rcases settled with hP | hF
    · have h := (cPos.2.1 hP).2; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_left hP]; omega
    · have h := (cPos.2.2 hF).2; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_right (by rw [hF]; decide)]; omega
  obtain ⟨hSubOk, hSubNat⟩ := scalar_sub_ok (marketAt c mktKey).totalQuote
    (if (marketAt c mktKey).outcome = OUTCOME_PASS then (posAt c posKey).passQuote else (posAt c posKey).failQuote) hWinLe
  refine ⟨⟨auth, addr, oq⟩, nfq, hWinLe, covQ, ⟨⟨_⟩, ?_, hSubNat⟩⟩
  dsimp only [redeemQuoteHandler]
  rw [scalar_bind_ok]; exact ⟨_, hSubOk, (scalar_pure_ok _ _).mpr rfl⟩

theorem lpBaseExitLiveness : LpBaseExitLiveness := by
  intro dep c mktKey headFirst settledFlag dec bump on isMkt
  dsimp only
  intro settled
  obtain ⟨_, ⟨auth, addr, ob, _⟩, nfb, _, covB, _, claims⟩ :=
    theVaultsHoldEveryClaim dep c mktKey on isMkt
  have cNil := claims [] (by simp) (fun _ h => nomatch h)
  have hWinLe : (if (marketAt c mktKey).outcome = OUTCOME_PASS
      then (marketAt c mktKey).passBase else (marketAt c mktKey).failBase).toNat ≤
      (marketAt c mktKey).totalBase.toNat := by
    rcases settled with hP | hF
    · have h := (cNil.2.1 hP).1; simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_left hP]; exact h
    · have h := (cNil.2.2 hF).1; simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_right (by rw [hF]; decide)]; exact h
  obtain ⟨hSubOk, hSubNat⟩ := scalar_sub_ok (marketAt c mktKey).totalBase
    (if (marketAt c mktKey).outcome = OUTCOME_PASS then (marketAt c mktKey).passBase else (marketAt c mktKey).failBase) hWinLe
  refine ⟨⟨auth, addr, ob⟩, nfb, hWinLe, covB, ⟨⟨_⟩, ?_, hSubNat⟩⟩
  dsimp only [redeemLpBaseHandler]
  rw [scalar_bind_ok]; exact ⟨_, hSubOk, (scalar_pure_ok _ _).mpr rfl⟩

theorem lpQuoteExitLiveness : LpQuoteExitLiveness := by
  intro dep c mktKey headFirst settledFlag dec bump on isMkt
  dsimp only
  intro settled
  obtain ⟨_, ⟨auth, addr, _, oq⟩, _, nfq, _, covQ, claims⟩ :=
    theVaultsHoldEveryClaim dep c mktKey on isMkt
  have cNil := claims [] (by simp) (fun _ h => nomatch h)
  have hWinLe : (if (marketAt c mktKey).outcome = OUTCOME_PASS
      then (marketAt c mktKey).passQuote else (marketAt c mktKey).failQuote).toNat ≤
      (marketAt c mktKey).totalQuote.toNat := by
    rcases settled with hP | hF
    · have h := (cNil.2.1 hP).2; simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_left hP]; exact h
    · have h := (cNil.2.2 hF).2; simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
      rw [ite_eq_right (by rw [hF]; decide)]; exact h
  obtain ⟨hSubOk, hSubNat⟩ := scalar_sub_ok (marketAt c mktKey).totalQuote
    (if (marketAt c mktKey).outcome = OUTCOME_PASS then (marketAt c mktKey).passQuote else (marketAt c mktKey).failQuote) hWinLe
  refine ⟨⟨auth, addr, oq⟩, nfq, hWinLe, covQ, ⟨⟨_⟩, ?_, hSubNat⟩⟩
  dsimp only [redeemLpQuoteHandler]
  rw [scalar_bind_ok]; exact ⟨_, hSubOk, (scalar_pure_ok _ _).mpr rfl⟩

/-- Combined exit-liveness promise bundle for `futarchy_gov.so`. -/
theorem exitPromises : ExitPromises :=
  ⟨finalize_liveness_checked, finalize_bounded_window_liveness,
    traderBaseExitLiveness, traderQuoteExitLiveness, lpBaseExitLiveness, lpQuoteExitLiveness⟩

end Futarchy.Proofs.Exit
