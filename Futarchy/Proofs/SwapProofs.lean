import Futarchy.Layout
import Futarchy.Impl.Trade

/-!
# Futarchy.Proofs.SwapProofs

Machine-checked Lean 4 proofs for the Futarchy constant-product decision-market swap:
1. Constant-product monotonicity: `k' = resBase' * resQuote' ≥ resBase * resQuote = k`
   for both swap directions (`dir = 0`: sell base for quote; `dir = 1`: sell quote for base).
2. Strict reserve positivity: `resBase' > 0` and `resQuote' > 0`.
3. Exact per-world conservation: `resBase' + traderBase' = resBase + traderBase` and
   `resQuote' + traderQuote' = resQuote + traderQuote`.
4. Non-interference across conditional worlds: trading Pass leaves Fail untouched, and vice versa.
5. Exact refinement linking `computeTrade` (the compiled `UInt64` handler computation) to the
   pure `Nat` specification `cpmmOutNat`.

Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
set_option autoImplicit false

namespace Futarchy.Proofs

open Futarchy LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- State of one conditional pool (Pass or Fail) and one trader's matching conditional balances. -/
structure WorldState where
  resBase     : Nat
  resQuote    : Nat
  traderBase  : Nat
  traderQuote : Nat
  deriving DecidableEq, Repr

/-- Combined two-world state (Pass world and Fail world). -/
structure DualWorld where
  pass : WorldState
  fail : WorldState
  deriving DecidableEq, Repr

/-- Pure `Nat` step for selling `amt` base for quote inside a single conditional world. -/
def sellBase (w : WorldState) (amt : Nat) : WorldState :=
  let out := cpmmOutNat w.resBase w.resQuote amt
  { resBase     := w.resBase + amt
    resQuote    := w.resQuote - out
    traderBase  := w.traderBase - amt
    traderQuote := w.traderQuote + out }

/-- Pure `Nat` step for selling `amt` quote for base inside a single conditional world. -/
def sellQuote (w : WorldState) (amt : Nat) : WorldState :=
  let out := cpmmOutNat w.resQuote w.resBase amt
  { resBase     := w.resBase - out
    resQuote    := w.resQuote + amt
    traderBase  := w.traderBase + out
    traderQuote := w.traderQuote - amt }

/-- Pure `Nat` step for `TradePass`. -/
def tradePassStep (d : DualWorld) (dir : Bool) (amt : Nat) : DualWorld :=
  { pass := if dir then sellQuote d.pass amt else sellBase d.pass amt
    fail := d.fail }

/-- Pure `Nat` step for `TradeFail`. -/
def tradeFailStep (d : DualWorld) (dir : Bool) (amt : Nat) : DualWorld :=
  { pass := d.pass
    fail := if dir then sellQuote d.fail amt else sellBase d.fail amt }

/-- Constant-product invariant `k' ≥ k` when selling base for quote. -/
theorem sellBase_k_mono (w : WorldState) (amt : Nat) :
    (sellBase w amt).resBase * (sellBase w amt).resQuote ≥ w.resBase * w.resQuote := by
  dsimp only [sellBase, cpmmOutNat] at *
  let denom := w.resBase + amt
  let out := amt * w.resQuote / denom
  have hFloor : out * denom ≤ amt * w.resQuote := Nat.div_mul_le_self (amt * w.resQuote) denom
  have hSub : denom * (w.resQuote - out) = denom * w.resQuote - denom * out := Nat.mul_sub denom w.resQuote out
  have hExpand : denom * w.resQuote = w.resBase * w.resQuote + amt * w.resQuote := Nat.add_mul w.resBase amt w.resQuote
  have hComm : denom * out = out * denom := Nat.mul_comm denom out
  show denom * (w.resQuote - out) ≥ w.resBase * w.resQuote
  omega

/-- Constant-product invariant `k' ≥ k` when selling quote for base. -/
theorem sellQuote_k_mono (w : WorldState) (amt : Nat) :
    (sellQuote w amt).resBase * (sellQuote w amt).resQuote ≥ w.resBase * w.resQuote := by
  dsimp only [sellQuote, cpmmOutNat] at *
  let denom := w.resQuote + amt
  let out := amt * w.resBase / denom
  have hFloor : out * denom ≤ amt * w.resBase := Nat.div_mul_le_self (amt * w.resBase) denom
  have hSub : (w.resBase - out) * denom = w.resBase * denom - out * denom := Nat.sub_mul w.resBase out denom
  have hExpand : w.resBase * denom = w.resBase * w.resQuote + w.resBase * amt := Nat.mul_add w.resBase w.resQuote amt
  have hComm : w.resBase * amt = amt * w.resBase := Nat.mul_comm w.resBase amt
  show (w.resBase - out) * denom ≥ w.resBase * w.resQuote
  omega

/-- Reserves stay strictly positive after `sellBase`. -/
theorem sellBase_reserves_pos (w : WorldState) (amt : Nat)
    (hB : 0 < w.resBase) (hOutLt : cpmmOutNat w.resBase w.resQuote amt < w.resQuote) :
    0 < (sellBase w amt).resBase ∧ 0 < (sellBase w amt).resQuote := by
  dsimp only [sellBase]
  omega

/-- Reserves stay strictly positive after `sellQuote`. -/
theorem sellQuote_reserves_pos (w : WorldState) (amt : Nat)
    (hQ : 0 < w.resQuote) (hOutLt : cpmmOutNat w.resQuote w.resBase amt < w.resBase) :
    0 < (sellQuote w amt).resBase ∧ 0 < (sellQuote w amt).resQuote := by
  dsimp only [sellQuote]
  omega

/-- Exact base & quote conservation for `sellBase`. -/
theorem sellBase_conservation (w : WorldState) (amt : Nat)
    (hTB : amt ≤ w.traderBase)
    (hOutLe : cpmmOutNat w.resBase w.resQuote amt ≤ w.resQuote) :
    (sellBase w amt).resBase + (sellBase w amt).traderBase = w.resBase + w.traderBase ∧
    (sellBase w amt).resQuote + (sellBase w amt).traderQuote = w.resQuote + w.traderQuote := by
  dsimp only [sellBase]
  constructor <;> omega

/-- Exact base & quote conservation for `sellQuote`. -/
theorem sellQuote_conservation (w : WorldState) (amt : Nat)
    (hTQ : amt ≤ w.traderQuote)
    (hOutLe : cpmmOutNat w.resQuote w.resBase amt ≤ w.resBase) :
    (sellQuote w amt).resBase + (sellQuote w amt).traderBase = w.resBase + w.traderBase ∧
    (sellQuote w amt).resQuote + (sellQuote w amt).traderQuote = w.resQuote + w.traderQuote := by
  dsimp only [sellQuote]
  constructor <;> omega

/-- World isolation: `TradePass` never mutates the Fail world. -/
theorem tradePass_preserves_fail (d : DualWorld) (dir : Bool) (amt : Nat) :
    (tradePassStep d dir amt).fail = d.fail := rfl

/-- World isolation: `TradeFail` never mutates the Pass world. -/
theorem tradeFail_preserves_pass (d : DualWorld) (dir : Bool) (amt : Nat) :
    (tradeFailStep d dir amt).pass = d.pass := rfl

/-! ### Exact Refinement from Executable `computeTrade` to Pure `Nat` Spec -/

private theorem scalar_bind_ok_iff {α β : Type} (m : Scalar α) (f : α → Scalar β) (b : β) :
    (m >>= f).eval = .ok b ↔ ∃ a, m.eval = .ok a ∧ (f a).eval = .ok b := by
  show (m.eval >>= fun a => (f a).eval) = .ok b ↔ _
  cases m.eval with
  | error e => simp [Bind.bind, Except.bind]
  | ok a => simp [Bind.bind, Except.bind]

private theorem scalar_pure_ok_iff {α : Type} (a b : α) :
    (Pure.pure a : Scalar α).eval = .ok b ↔ b = a := by
  change Except.ok a = Except.ok b ↔ b = a
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

private theorem scalar_req_ok_iff (p : Bool) (err : UInt64) :
    (Scalar.require p err).eval = .ok () ↔ p = true := by
  change (if p = true then Except.ok () else Except.error err) = Except.ok () ↔ p = true
  cases p <;> simp

private theorem scalar_add_ok (a b r : UInt64) :
    (Scalar.add a b).eval = .ok r → r.toNat = a.toNat + b.toNat := by
  intro h
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok r at h
  split at h
  · rename_i hlt
    cases h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]
  · cases h

private theorem scalar_sub_ok (a b r : UInt64) :
    (Scalar.sub a b).eval = .ok r → b.toNat ≤ a.toNat ∧ r.toNat = a.toNat - b.toNat := by
  intro h
  change (if b.toNat ≤ a.toNat then Except.ok (a - b) else Except.error _) = .ok r at h
  split at h
  · rename_i hle
    cases h
    exact ⟨hle, UInt64.toNat_sub_of_le a b hle⟩
  · cases h

private theorem scalar_mulDiv_ok (a b d r : UInt64) :
    (Scalar.mulDiv a b d).eval = .ok r →
      d.toNat ≠ 0 ∧ r.toNat = (a.toNat * b.toNat) / d.toNat := by
  intro h
  change (if d ≠ 0 ∧ (a.toNat * b.toNat) / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat ((a.toNat * b.toNat) / d.toNat)) else Except.error _) = .ok r at h
  split at h
  · rename_i hc
    cases h
    refine ⟨fun hz => hc.1 (UInt64.toNat_inj.mp hz), ?_⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc.2]
  · cases h

/-- Any successful execution of the compiled `computeTrade` handler satisfies:
    1. `out` matches the exact floor constant-product formula `cpmmOutNat`,
    2. constant product strictly or weakly increases (`k' ≥ k`),
    3. both post-trade reserves are strictly positive,
    4. both base and quote totals (`res + trader`) are conserved exactly. -/
theorem computeTrade_sound (v : TradeView) (slot : UInt64) (isPass : Bool) (out : TradeOut)
    (hResB : 0 < (if isPass then v.passBase else v.failBase).toNat)
    (hResQ : 0 < (if isPass then v.passQuote else v.failQuote).toNat)
    (hOk : (computeTrade v slot isPass).eval = .ok out) :
    let resBase  := (if isPass then v.passBase else v.failBase).toNat
    let resQuote := (if isPass then v.passQuote else v.failQuote).toNat
    out.newResBase.toNat * out.newResQuote.toNat ≥ resBase * resQuote ∧
    0 < out.newResBase.toNat ∧
    0 < out.newResQuote.toNat ∧
    out.newResBase.toNat + out.newPosBase.toNat = resBase + v.posBase.toNat ∧
    out.newResQuote.toNat + out.newPosQuote.toNat = resQuote + v.posQuote.toNat := by
  dsimp only [computeTrade] at hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨passTwap', _, hOk⟩ := hOk
  rw [scalar_bind_ok_iff] at hOk; obtain ⟨failTwap', _, hOk⟩ := hOk
  let resBase := if isPass then v.passBase else v.failBase
  let resQuote := if isPass then v.passQuote else v.failQuote
  change (if v.dir == 0 then do
      let newPosBase ← Scalar.sub v.posBase v.amount
      let denom ← Scalar.add resBase v.amount
      let out ← Scalar.mulDiv v.amount resQuote denom
      Scalar.require (out > 0 && out < resQuote) FErr.zeroOutput
      let newResQuote ← Scalar.sub resQuote out
      let newPosQuote ← Scalar.add v.posQuote out
      return (⟨passTwap', failTwap', denom, newResQuote, newPosBase, newPosQuote, out⟩ : TradeOut)
    else do
      let newPosQuote ← Scalar.sub v.posQuote v.amount
      let denom ← Scalar.add resQuote v.amount
      let out ← Scalar.mulDiv v.amount resBase denom
      Scalar.require (out > 0 && out < resBase) FErr.zeroOutput
      let newResBase ← Scalar.sub resBase out
      let newPosBase ← Scalar.add v.posBase out
      return (⟨passTwap', failTwap', newResBase, denom, newPosBase, newPosQuote, out⟩ : TradeOut)).eval = .ok out at hOk
  by_cases hdir : (v.dir == 0) = true
  · simp only [hdir, ↓reduceIte] at hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨npb, hNpb, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨denom, hDenom, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨amtOut, hAmtOut, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, hOutCond, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨nrq, hNrq, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨npq, hNpq, hOk⟩ := hOk
    rw [scalar_pure_ok_iff] at hOk; subst hOk
    have ⟨hAmtLe, hNpbEq⟩ := scalar_sub_ok _ _ _ hNpb
    have hDenomEq := scalar_add_ok _ _ _ hDenom
    have ⟨_, hOutEq⟩ := scalar_mulDiv_ok _ _ _ _ hAmtOut
    have hOutLtBool := (scalar_req_ok_iff _ _).mp hOutCond
    have hOutLt : amtOut.toNat < resQuote.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutLtBool
      exact hOutLtBool.2
    have ⟨hOutLeQ, hNrqEq⟩ := scalar_sub_ok _ _ _ hNrq
    have hNpqEq := scalar_add_ok _ _ _ hNpq
    let w : WorldState := ⟨resBase.toNat, resQuote.toNat, v.posBase.toNat, v.posQuote.toNat⟩
    have hOutNat : amtOut.toNat = cpmmOutNat w.resBase w.resQuote v.amount.toNat := by
      dsimp only [cpmmOutNat, w]
      rw [hOutEq, hDenomEq]
    have hLe : cpmmOutNat w.resBase w.resQuote v.amount.toNat ≤ w.resQuote := by
      rw [← hOutNat]; exact hOutLeQ
    have hLt : cpmmOutNat w.resBase w.resQuote v.amount.toNat < w.resQuote := by
      rw [← hOutNat]; exact hOutLt
    have hk := sellBase_k_mono w v.amount.toNat
    have hpos := sellBase_reserves_pos w v.amount.toNat hResB hLt
    have hcons := sellBase_conservation w v.amount.toNat hAmtLe hLe
    dsimp only [sellBase, w] at hk hpos hcons
    simp only [hDenomEq, hNrqEq, hNpbEq, hNpqEq, hOutNat]
    exact ⟨hk, hpos.1, hpos.2, hcons.1, hcons.2⟩
  · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨npq, hNpq, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨denom, hDenom, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨amtOut, hAmtOut, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨_, hOutCond, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨nrb, hNrb, hOk⟩ := hOk
    rw [scalar_bind_ok_iff] at hOk; obtain ⟨npb, hNpb, hOk⟩ := hOk
    rw [scalar_pure_ok_iff] at hOk; subst hOk
    have ⟨hAmtLe, hNpqEq⟩ := scalar_sub_ok _ _ _ hNpq
    have hDenomEq := scalar_add_ok _ _ _ hDenom
    have ⟨_, hOutEq⟩ := scalar_mulDiv_ok _ _ _ _ hAmtOut
    have hOutLtBool := (scalar_req_ok_iff _ _).mp hOutCond
    have hOutLt : amtOut.toNat < resBase.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutLtBool
      exact hOutLtBool.2
    have ⟨hOutLeB, hNrbEq⟩ := scalar_sub_ok _ _ _ hNrb
    have hNpbEq := scalar_add_ok _ _ _ hNpb
    let w : WorldState := ⟨resBase.toNat, resQuote.toNat, v.posBase.toNat, v.posQuote.toNat⟩
    have hOutNat : amtOut.toNat = cpmmOutNat w.resQuote w.resBase v.amount.toNat := by
      dsimp only [cpmmOutNat, w]
      rw [hOutEq, hDenomEq]
    have hLe : cpmmOutNat w.resQuote w.resBase v.amount.toNat ≤ w.resBase := by
      rw [← hOutNat]; exact hOutLeB
    have hLt : cpmmOutNat w.resQuote w.resBase v.amount.toNat < w.resBase := by
      rw [← hOutNat]; exact hOutLt
    have hk := sellQuote_k_mono w v.amount.toNat
    have hpos := sellQuote_reserves_pos w v.amount.toNat hResQ hLt
    have hcons := sellQuote_conservation w v.amount.toNat hAmtLe hLe
    dsimp only [sellQuote, w] at hk hpos hcons
    simp only [hNrbEq, hDenomEq, hNpbEq, hNpqEq, hOutNat]
    exact ⟨hk, hpos.1, hpos.2, hcons.1, hcons.2⟩

end Futarchy.Proofs
