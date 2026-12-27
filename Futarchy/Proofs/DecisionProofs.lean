import Futarchy.Layout
import Futarchy.Impl.Propose
import Futarchy.Impl.Decide

/-!
# Futarchy.Proofs.DecisionProofs

Machine-checked Lean 4 proofs for Futarchy decision soundness and `IncentivesModule`
drop-in governance compatibility:
1. `passWinsU64_iff_nat`: the overflow-safe `UInt64` check `passWinsU64 passAvg failAvg thresholdBps`
   succeeds with `true` iff `passAvg * 10000 > failAvg * (10000 + thresholdBps)` (exact `Nat` spec!).
2. `finalize_decision_sound`: `finalizeHandler.compute` sets `out.passWins = true` iff
   `out.passAvg.toNat * 10000 > out.failAvg.toNat * (10000 + v.thresholdBps.toNat)`.
3. `propose_id_strictly_monotonic`: `proposeHandler.compute` strictly increments `nextProposalId`
   (`new.nextNumber.toNat = v.number.toNat + 1`), guaranteeing unique monotonic proposal IDs per realm.
4. `setByte4_preserves_header` & `setByte4_reads_back`: `setByte4` only modifies byte 4 (`passed`),
   preserving `magic`, `actionKind`, and `targetKind`, and reading back the exact written byte.
5. `one_proposal_per_number`: distinct proposals created under a strictly increasing `nextProposalId`
   counter always receive distinct `proposalId` values.

Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
set_option autoImplicit false

namespace Futarchy.Proofs

open Futarchy LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- Exact integer-division equivalence: `a * 10000 > b * (10000 + t)` iff
    `a > (b * (10000 + t)) / 10000`. -/
theorem passWinsNat_iff_div (a b t : Nat) :
    passWinsNat a b t ↔ a > (b * (10000 + t)) / 10000 := by
  unfold passWinsNat
  have h10k : (0 : Nat) < 10000 := by decide
  constructor
  · intro h
    exact (Nat.div_lt_iff_lt_mul h10k).mpr h
  · intro h
    exact (Nat.div_lt_iff_lt_mul h10k).mp h

private theorem scalar_bind_ok {α β : Type} (m : Scalar α) (f : α → Scalar β) (b : β) :
    (m >>= f).eval = .ok b ↔ ∃ a, m.eval = .ok a ∧ (f a).eval = .ok b := by
  show (m.eval >>= fun a => (f a).eval) = .ok b ↔ _
  cases m.eval with
  | error e => simp [Bind.bind, Except.bind]
  | ok a => simp [Bind.bind, Except.bind]

private theorem scalar_pure_ok {α : Type} (a b : α) :
    (Pure.pure a : Scalar α).eval = .ok b ↔ b = a := by
  change Except.ok a = Except.ok b ↔ b = a
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

private theorem scalar_add_ok' (a b r : UInt64) :
    (Scalar.add a b).eval = .ok r → r.toNat = a.toNat + b.toNat := by
  intro h
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok r at h
  split at h
  · rename_i hlt; cases h; rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]
  · cases h

private theorem scalar_mulDiv_ok' (a b d r : UInt64) :
    (Scalar.mulDiv a b d).eval = .ok r →
      d.toNat ≠ 0 ∧ r.toNat = (a.toNat * b.toNat) / d.toNat := by
  intro h
  change (if d ≠ 0 ∧ (a.toNat * b.toNat) / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat ((a.toNat * b.toNat) / d.toNat)) else Except.error _) = .ok r at h
  split at h
  · rename_i hc; cases h
    exact ⟨fun hz => hc.1 (UInt64.toNat_inj.mp hz),
      by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc.2]⟩
  · cases h

/-- Compiled `passWinsU64` exactly decides the pure `Nat` TWAP rule `passWinsNat`. -/
theorem passWinsU64_iff_nat (passAvg failAvg thresholdBps : UInt64) (res : Bool)
    (hOk : (passWinsU64 passAvg failAvg thresholdBps).eval = .ok res) :
    res = true ↔ passWinsNat passAvg.toNat failAvg.toNat thresholdBps.toNat := by
  dsimp only [passWinsU64] at hOk
  rw [scalar_bind_ok] at hOk; obtain ⟨mult, hMult, hOk⟩ := hOk
  rw [scalar_bind_ok] at hOk; obtain ⟨req, hReq, hOk⟩ := hOk
  rw [scalar_pure_ok] at hOk; subst hOk
  have hMultEq := scalar_add_ok' BPS_SCALE thresholdBps mult hMult
  have ⟨_, hReqEq⟩ := scalar_mulDiv_ok' failAvg mult BPS_SCALE req hReq
  have hBps : BPS_SCALE.toNat = 10000 := rfl
  rw [passWinsNat_iff_div]
  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hReqEq, hMultEq, hBps]

/-- `FinalizeMarket` sets `out.passWins = true` iff the market is seeded and
    `passAvg * 10000 > failAvg * (10000 + thresholdBps)`. Unseeded/half-seeded markets
    always finalize cleanly with `passWins = false` (`OUTCOME_FAIL`). -/
theorem finalize_decision_sound (v : FinalizeView) (slot : UInt64) (out : FinalizeOut)
    (hOk : ((finalizeHandler slot).compute v slot).eval = .ok out) :
    out.passWins = true ↔
      (v.passBase ≠ 0 ∧ v.passQuote ≠ 0 ∧ v.failBase ≠ 0 ∧ v.failQuote ≠ 0 ∧
       passWinsNat out.passAvg.toNat out.failAvg.toNat v.thresholdBps.toNat) := by
  dsimp only [finalizeHandler] at hOk
  rw [scalar_bind_ok] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  rw [scalar_bind_ok] at hOk; obtain ⟨windowSlots, _, hOk⟩ := hOk
  rw [scalar_bind_ok] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  by_cases hUnseeded : (v.passBase == 0 || v.passQuote == 0 || v.failBase == 0 || v.failQuote == 0) = true
  · simp only [hUnseeded, ↓reduceIte] at hOk
    rw [scalar_pure_ok] at hOk; subst hOk
    simp only [Bool.or_eq_true, beq_iff_eq] at hUnseeded
    constructor
    · intro h; cases h
    · rintro ⟨hpb, hpq, hfb, hfq, _⟩
      rcases hUnseeded with ((h | h) | h) | h <;> contradiction
  · simp only [hUnseeded, Bool.false_eq_true, ↓reduceIte] at hOk
    have hPos : v.passBase ≠ 0 ∧ v.passQuote ≠ 0 ∧ v.failBase ≠ 0 ∧ v.failQuote ≠ 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hUnseeded
      exact ⟨hUnseeded.1.1.1, hUnseeded.1.1.2, hUnseeded.1.2, hUnseeded.2⟩
    rw [scalar_bind_ok] at hOk; obtain ⟨dt, _, hOk⟩ := hOk
    rw [scalar_bind_ok] at hOk; obtain ⟨passPrice, _, hOk⟩ := hOk
    rw [scalar_bind_ok] at hOk; obtain ⟨failPrice, _, hOk⟩ := hOk
    rw [scalar_bind_ok] at hOk; obtain ⟨passAdd, _, hOk⟩ := hOk
    rw [scalar_bind_ok] at hOk; obtain ⟨failAdd, _, hOk⟩ := hOk
    rw [scalar_bind_ok] at hOk; obtain ⟨passTwap', _, hOk⟩ := hOk
    rw [scalar_bind_ok] at hOk; obtain ⟨failTwap', _, hOk⟩ := hOk
    rw [scalar_bind_ok] at hOk; obtain ⟨wins, hWins, hOk⟩ := hOk
    rw [scalar_pure_ok] at hOk; subst hOk
    have hIff := passWinsU64_iff_nat _ _ _ wins hWins
    constructor
    · intro h; exact ⟨hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2, hIff.mp h⟩
    · intro h; exact hIff.mpr h.2.2.2.2

/-- An unseeded or half-seeded market always finalizes cleanly to `OUTCOME_FAIL` (`passWins = false`,
    all TWAP fields zeroed) once `slot >= endSlot` and `endSlot > startSlot`. -/
theorem finalize_unseeded_fails (v : FinalizeView) (slot : UInt64)
    (hSlot : slot.toNat ≥ v.endSlot.toNat)
    (hWin : v.startSlot.toNat < v.endSlot.toNat)
    (hHalf : v.passBase = 0 ∨ v.passQuote = 0 ∨ v.failBase = 0 ∨ v.failQuote = 0) :
    ((finalizeHandler slot).compute v slot).eval = .ok ⟨0, 0, 0, 0, 0, false⟩ := by
  dsimp only [finalizeHandler]
  have hReqSlot : (Scalar.require (decide (slot ≥ v.endSlot)) FErr.marketOpen).eval = .ok () := by
    change (if decide (slot ≥ v.endSlot) = true then Except.ok () else Except.error _) = .ok ()
    simp [UInt64.le_iff_toNat_le, hSlot]
  have hSub : (Scalar.sub v.endSlot v.startSlot).eval = .ok (v.endSlot - v.startSlot) := by
    change (if v.startSlot.toNat ≤ v.endSlot.toNat then Except.ok (v.endSlot - v.startSlot) else Except.error _) = .ok _
    simp [Nat.le_of_lt hWin]
  have hWinPos : (v.endSlot - v.startSlot).toNat > 0 := by
    rw [UInt64.toNat_sub_of_le _ _ (Nat.le_of_lt hWin)]; omega
  have hReqWin : (Scalar.require (decide (v.endSlot - v.startSlot > 0)) FErr.badParams).eval = .ok () := by
    change (if decide (v.endSlot - v.startSlot > 0) = true then Except.ok () else Except.error _) = .ok ()
    simp [UInt64.lt_iff_toNat_lt, hWinPos]
  have hOr : (v.passBase == 0 || v.passQuote == 0 || v.failBase == 0 || v.failQuote == 0) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hHalf with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [scalar_bind_ok]; refine ⟨(), hReqSlot, ?_⟩
  rw [scalar_bind_ok]; refine ⟨v.endSlot - v.startSlot, hSub, ?_⟩
  rw [scalar_bind_ok]; refine ⟨(), hReqWin, ?_⟩
  simp only [hOr, ↓reduceIte]
  exact (scalar_pure_ok _ _).mpr rfl

/-- Whenever `base > 0`, `clampedSpotPrice base quote` ALWAYS succeeds (never overflows)
    and returns a price bounded above by `MAX_TWAP_PRICE`. -/
theorem clampedSpotPrice_le_max (base quote : UInt64) (hBase : 0 < base.toNat) :
    ∃ p : UInt64, (clampedSpotPrice base quote).eval = .ok p ∧ p.toNat ≤ MAX_TWAP_PRICE.toNat := by
  unfold clampedSpotPrice
  have hReq : (Scalar.require (decide (base > 0)) FErr.marketNotReady).eval = .ok () := by
    change (if decide (base > 0) = true then Except.ok () else Except.error _) = .ok ()
    simp [UInt64.lt_iff_toNat_lt, hBase]
  by_cases hRatio : quote / base ≥ MAX_TWAP_RATIO
  · refine ⟨MAX_TWAP_PRICE, ?_, Nat.le_refl _⟩
    rw [scalar_bind_ok]; refine ⟨(), hReq, ?_⟩
    simp only [hRatio, ↓reduceIte]
    exact (scalar_pure_ok _ _).mpr rfl
  · have hRatioLt : quote.toNat / base.toNat < MAX_TWAP_RATIO.toNat := by
      have hNotGe : ¬ MAX_TWAP_RATIO.toNat ≤ (quote / base).toNat :=
        fun hge => hRatio (UInt64.le_iff_toNat_le.mpr hge)
      rw [UInt64.toNat_div] at hNotGe
      omega
    have hDivMod : quote.toNat = base.toNat * (quote.toNat / base.toNat) + quote.toNat % base.toNat :=
      (Nat.div_add_mod quote.toNat base.toNat).symm
    have hModLt : quote.toNat % base.toNat < base.toNat := Nat.mod_lt _ hBase
    have hQuoteLt : quote.toNat < MAX_TWAP_RATIO.toNat * base.toNat := by
      have h1 : quote.toNat < (quote.toNat / base.toNat + 1) * base.toNat := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (quote.toNat / base.toNat) base.toNat]; omega
      have h2 : (quote.toNat / base.toNat + 1) * base.toNat ≤ MAX_TWAP_RATIO.toNat * base.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.lt_of_lt_of_le h1 h2
    have hScaleEq : MAX_TWAP_RATIO.toNat * TWAP_SCALE.toNat = MAX_TWAP_PRICE.toNat := by decide
    have hMaxLt : MAX_TWAP_PRICE.toNat < 2 ^ 64 := by decide
    have hRawLt : (quote.toNat * TWAP_SCALE.toNat) / base.toNat < MAX_TWAP_PRICE.toNat := by
      apply (Nat.div_lt_iff_lt_mul hBase).mpr
      calc quote.toNat * TWAP_SCALE.toNat
          < (MAX_TWAP_RATIO.toNat * base.toNat) * TWAP_SCALE.toNat :=
            Nat.mul_lt_mul_of_pos_right hQuoteLt (by decide)
        _ = (MAX_TWAP_RATIO.toNat * TWAP_SCALE.toNat) * base.toNat := by
            rw [Nat.mul_right_comm]
        _ = MAX_TWAP_PRICE.toNat * base.toNat := by rw [hScaleEq]
    have hBaseNe : base ≠ 0 := fun hz => by rw [hz] at hBase; simp at hBase
    let raw : UInt64 := UInt64.ofNat ((quote.toNat * TWAP_SCALE.toNat) / base.toNat)
    have hMulDivOk : (Scalar.mulDiv quote TWAP_SCALE base).eval = .ok raw := by
      change (if base ≠ 0 ∧ (quote.toNat * TWAP_SCALE.toNat) / base.toNat < 2 ^ 64 then
        Except.ok raw else Except.error _) = .ok raw
      simp [hBaseNe, Nat.lt_trans hRawLt hMaxLt]
    have hRawToNat : raw.toNat = (quote.toNat * TWAP_SCALE.toNat) / base.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hRawLt hMaxLt)]
    refine ⟨if raw > MAX_TWAP_PRICE then MAX_TWAP_PRICE else raw, ?_, ?_⟩
    · rw [scalar_bind_ok]; refine ⟨(), hReq, ?_⟩
      simp only [hRatio, ↓reduceIte]
      rw [scalar_bind_ok]; refine ⟨raw, hMulDivOk, ?_⟩
      exact (scalar_pure_ok _ _).mpr rfl
    · split
      · exact Nat.le_refl _
      · rw [hRawToNat]; exact Nat.le_of_lt hRawLt

/-- Cumulative TWAP accumulation over any bounded window cannot overflow `UInt64`. -/
theorem twap_window_no_overflow (windowSlots price : UInt64)
    (hWin : windowSlots.toNat ≤ MAX_TRADING_PERIOD.toNat)
    (hPrice : price.toNat ≤ MAX_TWAP_PRICE.toNat) :
    windowSlots.toNat * price.toNat < 2 ^ 64 := by
  calc windowSlots.toNat * price.toNat
      ≤ MAX_TRADING_PERIOD.toNat * MAX_TWAP_PRICE.toNat := Nat.mul_le_mul hWin hPrice
    _ < 2 ^ 64 := by decide

/-- `CreateProposal` strictly increments `nextProposalId` by exactly 1. -/
theorem propose_id_strictly_monotonic (v : Proposed) (slot : UInt64) (out : Opened)
    (hOk : ((proposeHandler slot).compute v slot).eval = .ok out) :
    out.nextNumber.toNat = v.number.toNat + 1 ∧ v.number.toNat < out.nextNumber.toNat := by
  dsimp only [proposeHandler] at hOk
  rw [scalar_bind_ok] at hOk; obtain ⟨votingEnd, _, hOk⟩ := hOk
  rw [scalar_bind_ok] at hOk; obtain ⟨nextNumber, hNext, hOk⟩ := hOk
  rw [scalar_pure_ok] at hOk; subst hOk
  have hEq := scalar_add_ok' v.number 1 nextNumber hNext
  have hOne : (1 : UInt64).toNat = 1 := rfl
  rw [hOne] at hEq
  exact ⟨hEq, by dsimp only; omega⟩

/-- One proposal per number: a strictly monotonic counter assigns distinct IDs at distinct sequence steps. -/
theorem one_proposal_per_number (id : Nat → Nat)
    (hStep : ∀ n, id (n + 1) = id n + 1)
    {i j : Nat} (hEq : id i = id j) : i = j := by
  have hClosed : ∀ n, id n = id 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hStep, ih]; omega
  rw [hClosed i, hClosed j] at hEq
  omega

private theorem testBit_u8_ge_8 (b : UInt8) (k : Nat) (hk : 8 ≤ k) :
    b.toNat.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : b.toNat < 2 ^ k := Nat.lt_of_lt_of_le b.toNat_lt hpow
  simp [Nat.div_eq_of_lt hlt]

private theorem testBit_255_ge_8 (k : Nat) (hk : 8 ≤ k) :
    (255 : Nat).testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : 255 < 2 ^ k := Nat.lt_of_lt_of_le (by decide) hpow
  simp [Nat.div_eq_of_lt hlt]

private theorem testBit_255_lt_8 (k : Nat) (hk : k < 8) :
    (255 : Nat).testBit k = true := by
  have h : ∀ j, j < 8 → (255 : Nat).testBit j = true := by decide
  exact h k hk

private theorem setByte4_testBit (w : UInt64) (b : UInt8) (i : Nat) (hi : i < 64) :
    (setByte4 w b).toNat.testBit i =
      if 32 ≤ i ∧ i < 40 then b.toNat.testBit (i - 32) else w.toNat.testBit i := by
  unfold setByte4
  have hsh32 : (32 : UInt64).toNat % 64 = 32 := by decide
  have hff : (0xFF : UInt64).toNat = 255 := by decide
  have hsz : UInt64.size = 2 ^ 64 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_not, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, Nat.testBit_or, Nat.testBit_and, hsh32, hff, hsz]
  have hlt : (255 <<< 32) < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt hlt]
  have hnot : ((2 ^ 64 - 1 - (255 <<< 32)).testBit i) = !((255 <<< 32).testBit i) := by
    have h2 : (2 ^ 64 - 1 - (255 <<< 32)) = ((2 ^ 64 - 1) ^^^ (255 <<< 32)) := by decide
    rw [h2, Nat.testBit_xor]
    have hall : (2 ^ 64 - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    simp [hall]
  have hmod : ((b.toNat <<< 32) % 2 ^ 64).testBit i = (b.toNat <<< 32).testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi]
  rw [hnot, hmod, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hge : 32 ≤ i
  · by_cases hlt8 : i < 40
    · have ht := testBit_255_lt_8 (i - 32) (by omega)
      simp [hge, hlt8, ht]
    · have hf := testBit_255_ge_8 (i - 32) (by omega)
      have hb := testBit_u8_ge_8 b (i - 32) (by omega)
      simp [hge, hlt8, hf, hb]
  · simp [hge]

private theorem u64_ext_testBit (x y : UInt64) (h : ∀ i, i < 64 → x.toNat.testBit i = y.toNat.testBit i) :
    x = y := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · have hx : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hy : y.toNat < 2 ^ i := Nat.lt_of_lt_of_le y.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]

/-- What passed stays: `setByte4` only updates the `passed` byte (bits 32..39) and leaves
    `magic` (bits 0..31), `actionKind` (bits 40..47), and `targetKind` (bits 48..55) intact. -/
theorem setByte4_preserves_header (w : UInt64) (b : UInt8) :
    (setByte4 w b &&& (0xFFFFFFFF : UInt64)) = (w &&& (0xFFFFFFFF : UInt64)) ∧
    ((setByte4 w b >>> 40) &&& (0xFF : UInt64)) = ((w >>> 40) &&& (0xFF : UInt64)) ∧
    ((setByte4 w b >>> 48) &&& (0xFF : UInt64)) = ((w >>> 48) &&& (0xFF : UInt64)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply u64_ext_testBit; intro i hi
    simp only [UInt64.toNat_and, Nat.testBit_and, setByte4_testBit w b i hi]
    by_cases h32 : i < 32
    · simp [show ¬(32 ≤ i ∧ i < 40) by omega]
    · have hm : (4294967295 : Nat).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : (4294967295 : Nat) < 2 ^ i :=
          Nat.lt_of_lt_of_le (by decide : (4294967295 : Nat) < 2 ^ 32)
            (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.div_eq_of_lt hlt]
      change ((if 32 ≤ i ∧ i < 40 then b.toNat.testBit (i - 32) else w.toNat.testBit i) &&
        (4294967295 : Nat).testBit i) = (w.toNat.testBit i && (4294967295 : Nat).testBit i)
      simp [hm]
  · apply u64_ext_testBit; intro i hi
    have hsh40 : (40 : UInt64).toNat % 64 = 40 := by decide
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, hsh40]
    by_cases h8 : i < 8
    · rw [setByte4_testBit w b (40 + i) (by omega)]
      simp [show ¬(32 ≤ 40 + i ∧ 40 + i < 40) by omega]
    · have hm : (255 : Nat).testBit i = false := testBit_255_ge_8 i (by omega)
      change ((setByte4 w b).toNat.testBit (40 + i) && (255 : Nat).testBit i) =
        (w.toNat.testBit (40 + i) && (255 : Nat).testBit i)
      simp [hm]
  · apply u64_ext_testBit; intro i hi
    have hsh48 : (48 : UInt64).toNat % 64 = 48 := by decide
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, hsh48]
    by_cases h8 : i < 8
    · rw [setByte4_testBit w b (48 + i) (by omega)]
      simp [show ¬(32 ≤ 48 + i ∧ 48 + i < 40) by omega]
    · have hm : (255 : Nat).testBit i = false := testBit_255_ge_8 i (by omega)
      change ((setByte4 w b).toNat.testBit (48 + i) && (255 : Nat).testBit i) =
        (w.toNat.testBit (48 + i) && (255 : Nat).testBit i)
      simp [hm]

/-- `setByte4` writes the exact `passed` value into byte 4 (bits 32..39). -/
theorem setByte4_reads_back (w : UInt64) (b : UInt8) :
    ((setByte4 w b >>> 32) &&& 0xFF) = b.toUInt64 := by
  apply u64_ext_testBit; intro i hi
  have hsh32 : (32 : UInt64).toNat % 64 = 32 := by decide
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64,
    Nat.testBit_and, Nat.testBit_shiftRight, hsh32]
  by_cases h8 : i < 8
  · rw [setByte4_testBit w b (32 + i) (by omega)]
    have hcond : 32 ≤ 32 + i ∧ 32 + i < 40 := by omega
    have hsub : 32 + i - 32 = i := by omega
    have hm : (255 : Nat).testBit i = true := testBit_255_lt_8 i h8
    simp only [hcond, hsub, and_self, ↓reduceIte]
    change (b.toNat.testBit i && (255 : Nat).testBit i) = b.toNat.testBit i
    simp [hm]
  · have hm : (255 : Nat).testBit i = false := testBit_255_ge_8 i (by omega)
    have hb : b.toNat.testBit i = false := testBit_u8_ge_8 b i (by omega)
    change ((setByte4 w b).toNat.testBit (32 + i) && (255 : Nat).testBit i) = b.toNat.testBit i
    simp [hm, hb]

end Futarchy.Proofs
