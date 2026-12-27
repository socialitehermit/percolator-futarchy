import Futarchy.Layout
import Futarchy.Proofs.SwapProofs

/-!
# Futarchy.Proofs.SolvencyProofs

Machine-checked Lean 4 solvency and full-reserve accounting proofs for one asset side
(Base or Quote) of a `FutarchyMarket` across its entire lifecycle:
- `Seed`: LP seeds `amt` into both Pass and Fail pool reserves and adds `amt` to `totalLocked`.
- `Deposit`: Trader splits `amt` real tokens into `amt` Pass + `amt` Fail conditional tokens.
- `Merge`: Trader burns `amt ≤ min(pass, fail)` conditional tokens and withdraws `amt` real tokens.
- `TradePass` / `TradeFail`: Swapping inside one conditional world conserves `pool + Σ traders`.
- `Finalize`: Outcome fixed to `1` (Pass won) or `2` (Fail won); balances unchanged.
- `Redeem`: After settlement, trader withdraws winning balance and zeroes both Pass & Fail claims.
- `RedeemLp`: After settlement, LP withdraws winning pool reserve and zeroes both pool reserves.

Main theorems:
1. `MarketSide.Solvent` (`poolPass + sumPass = totalLocked ∧ poolFail + sumFail = totalLocked`)
   is preserved by every pre-settlement operation (`seed`, `deposit`, `merge`, `tradePass`, `tradeFail`).
2. `MarketSide.WinningSolvent` (`winPool + sumWin = totalLocked`) holds immediately at settlement
   under EITHER outcome (`outcome = 1` or `outcome = 2`), and is preserved by every `redeem` and `redeemLp`.
3. Every individual trader's winning claim and the LP's winning pool reserve are bounded by `totalLocked`,
   and when all winning holders + LP redeem, `totalLocked = 0` with zero insolvency or trapped dust!

Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
set_option autoImplicit false

namespace Futarchy.Proofs

/-- One trader's Pass and Fail conditional balances for a single asset (Base or Quote). -/
structure CondBal where
  pass : Nat
  fail : Nat
  deriving DecidableEq, Repr

/-- Abstract single-asset ledger state of a `FutarchyMarket` for a fixed list of traders. -/
structure MarketSide where
  poolPass    : Nat
  poolFail    : Nat
  totalLocked : Nat
  traders     : List CondBal
  outcome     : Nat   -- 0 = open, 1 = pass won, 2 = fail won
  deriving DecidableEq, Repr

/-- Sum of Pass conditional balances across a list of traders. -/
def sumPass : List CondBal → Nat
  | []      => 0
  | t :: ts => t.pass + sumPass ts

/-- Sum of Fail conditional balances across a list of traders. -/
def sumFail : List CondBal → Nat
  | []      => 0
  | t :: ts => t.fail + sumFail ts

/-- Winning pool reserve given `outcome` (`1` = Pass, `2` = Fail). -/
def MarketSide.winPool (m : MarketSide) : Nat :=
  if m.outcome = 1 then m.poolPass else m.poolFail

/-- Sum of winning trader claims given `outcome`. -/
def MarketSide.sumWin (m : MarketSide) : Nat :=
  if m.outcome = 1 then sumPass m.traders else sumFail m.traders

/-- Pre-settlement full-reserve invariant: both conditional worlds independently equal `totalLocked`. -/
def MarketSide.Solvent (m : MarketSide) : Prop :=
  m.poolPass + sumPass m.traders = m.totalLocked ∧
  m.poolFail + sumFail m.traders = m.totalLocked

/-- Post-settlement full-reserve invariant: winning claims + winning pool reserve equal `totalLocked`. -/
def MarketSide.WinningSolvent (m : MarketSide) : Prop :=
  m.winPool + m.sumWin = m.totalLocked

/-- Freshly opened market (0 reserves, 0 locked, 0 traders) is solvent. -/
theorem empty_market_solvent :
    (MarketSide.mk 0 0 0 [] 0).Solvent := by
  exact ⟨rfl, rfl⟩

/-- Opening a new trader position (with zero Pass/Fail balances) preserves solvency. -/
theorem open_position_solvent (m : MarketSide) (h : m.Solvent) :
    ({ m with traders := ⟨0, 0⟩ :: m.traders }).Solvent := by
  obtain ⟨hp, hf⟩ := h
  exact ⟨by dsimp [sumPass]; omega, by dsimp [sumFail]; omega⟩

/-- Helper: update element `i` in a list of `CondBal` (leaving all other indices unchanged). -/
def setAt : List CondBal → Nat → CondBal → List CondBal
  | [],      _,     _ => []
  | _ :: ts, 0,     b => b :: ts
  | t :: ts, i + 1, b => t :: setAt ts i b

/-- Safe indexed lookup returning `⟨0, 0⟩` out of bounds. -/
def getAt : List CondBal → Nat → CondBal
  | [],      _     => ⟨0, 0⟩
  | t :: _,  0     => t
  | _ :: ts, i + 1 => getAt ts i

theorem sumPass_setAt (ts : List CondBal) (i : Nat) (b : CondBal) (hi : i < ts.length) :
    sumPass (setAt ts i b) + (getAt ts i).pass = sumPass ts + b.pass := by
  induction ts generalizing i with
  | nil => cases hi
  | cons t ts ih =>
    cases i with
    | zero =>
      dsimp only [setAt, getAt, sumPass]
      omega
    | succ i =>
      dsimp only [setAt, getAt, sumPass]
      have h := ih i (Nat.lt_of_succ_lt_succ hi)
      omega

theorem sumFail_setAt (ts : List CondBal) (i : Nat) (b : CondBal) (hi : i < ts.length) :
    sumFail (setAt ts i b) + (getAt ts i).fail = sumFail ts + b.fail := by
  induction ts generalizing i with
  | nil => cases hi
  | cons t ts ih =>
    cases i with
    | zero =>
      dsimp only [setAt, getAt, sumFail]
      omega
    | succ i =>
      dsimp only [setAt, getAt, sumFail]
      have h := ih i (Nat.lt_of_succ_lt_succ hi)
      omega

/-- `Seed` preserves full-reserve solvency in both conditional worlds. -/
theorem seed_solvent (m : MarketSide) (amt : Nat) (h : m.Solvent) :
    ({ m with
      poolPass    := m.poolPass + amt
      poolFail    := m.poolFail + amt
      totalLocked := m.totalLocked + amt }).Solvent := by
  obtain ⟨hp, hf⟩ := h
  exact ⟨by dsimp; omega, by dsimp; omega⟩

/-- `Deposit` (1:1 mint into Pass + Fail) preserves full-reserve solvency. -/
theorem deposit_solvent (m : MarketSide) (i amt : Nat)
    (hi : i < m.traders.length) (h : m.Solvent) :
    let old := getAt m.traders i
    ({ m with
      totalLocked := m.totalLocked + amt
      traders     := setAt m.traders i ⟨old.pass + amt, old.fail + amt⟩ }).Solvent := by
  obtain ⟨hp, hf⟩ := h
  unfold MarketSide.Solvent
  dsimp only
  have hsp := sumPass_setAt m.traders i ⟨(getAt m.traders i).pass + amt, (getAt m.traders i).fail + amt⟩ hi
  have hsf := sumFail_setAt m.traders i ⟨(getAt m.traders i).pass + amt, (getAt m.traders i).fail + amt⟩ hi
  dsimp only at hsp hsf
  exact ⟨by omega, by omega⟩

/-- `Merge` (1:1 burn from Pass + Fail with `amt ≤ min(pass, fail)`) preserves full-reserve solvency. -/
theorem merge_solvent (m : MarketSide) (i amt : Nat)
    (hi : i < m.traders.length)
    (hPass : amt ≤ (getAt m.traders i).pass)
    (hFail : amt ≤ (getAt m.traders i).fail)
    (h : m.Solvent) :
    let old := getAt m.traders i
    ({ m with
      totalLocked := m.totalLocked - amt
      traders     := setAt m.traders i ⟨old.pass - amt, old.fail - amt⟩ }).Solvent := by
  obtain ⟨hp, hf⟩ := h
  unfold MarketSide.Solvent
  dsimp only
  have hsp := sumPass_setAt m.traders i ⟨(getAt m.traders i).pass - amt, (getAt m.traders i).fail - amt⟩ hi
  have hsf := sumFail_setAt m.traders i ⟨(getAt m.traders i).pass - amt, (getAt m.traders i).fail - amt⟩ hi
  dsimp only at hsp hsf
  exact ⟨by omega, by omega⟩

/-- Any conservative swap step inside the Pass world preserves full-reserve solvency in both worlds. -/
theorem tradePass_solvent (m : MarketSide) (i newPoolPass newTraderPass : Nat)
    (hi : i < m.traders.length)
    (hCons : newPoolPass + newTraderPass = m.poolPass + (getAt m.traders i).pass)
    (h : m.Solvent) :
    let old := getAt m.traders i
    ({ m with
      poolPass := newPoolPass
      traders  := setAt m.traders i ⟨newTraderPass, old.fail⟩ }).Solvent := by
  obtain ⟨hp, hf⟩ := h
  unfold MarketSide.Solvent
  dsimp only
  have hsp := sumPass_setAt m.traders i ⟨newTraderPass, (getAt m.traders i).fail⟩ hi
  have hsf := sumFail_setAt m.traders i ⟨newTraderPass, (getAt m.traders i).fail⟩ hi
  dsimp only at hsp hsf
  exact ⟨by omega, by omega⟩

/-- Any conservative swap step inside the Fail world preserves full-reserve solvency in both worlds. -/
theorem tradeFail_solvent (m : MarketSide) (i newPoolFail newTraderFail : Nat)
    (hi : i < m.traders.length)
    (hCons : newPoolFail + newTraderFail = m.poolFail + (getAt m.traders i).fail)
    (h : m.Solvent) :
    let old := getAt m.traders i
    ({ m with
      poolFail := newPoolFail
      traders  := setAt m.traders i ⟨old.pass, newTraderFail⟩ }).Solvent := by
  obtain ⟨hp, hf⟩ := h
  unfold MarketSide.Solvent
  dsimp only
  have hsp := sumPass_setAt m.traders i ⟨(getAt m.traders i).pass, newTraderFail⟩ hi
  have hsf := sumFail_setAt m.traders i ⟨(getAt m.traders i).pass, newTraderFail⟩ hi
  dsimp only at hsp hsf
  exact ⟨by omega, by omega⟩

/-- At settlement under EITHER outcome (`outcome = 1` or `outcome = 2`),
    total winning claims (`winPool + sumWin`) equal `totalLocked`. -/
theorem finalize_winning_solvent (m : MarketSide) (out : Nat)
    (hOut : out = 1 ∨ out = 2) (h : m.Solvent) :
    ({ m with outcome := out }).WinningSolvent := by
  obtain ⟨hp, hf⟩ := h
  unfold MarketSide.WinningSolvent MarketSide.winPool MarketSide.sumWin
  rcases hOut with rfl | rfl
  · simpa using hp
  · simpa using hf

/-- Trader post-settlement redemption preserves `WinningSolvent` and can never exceed `totalLocked`. -/
theorem redeem_winning_solvent (m : MarketSide) (i : Nat)
    (hi : i < m.traders.length) (h : m.WinningSolvent) :
    let old := getAt m.traders i
    let winAmt := if m.outcome = 1 then old.pass else old.fail
    winAmt ≤ m.totalLocked ∧
    ({ m with
      totalLocked := m.totalLocked - winAmt
      traders     := setAt m.traders i ⟨0, 0⟩ }).WinningSolvent := by
  unfold MarketSide.WinningSolvent MarketSide.winPool MarketSide.sumWin at *
  by_cases ho : m.outcome = 1
  · simp only [ho, ↓reduceIte] at h ⊢
    have hsp := sumPass_setAt m.traders i ⟨0, 0⟩ hi
    dsimp only at hsp
    exact ⟨by omega, by omega⟩
  · simp only [ho, ↓reduceIte] at h ⊢
    have hsf := sumFail_setAt m.traders i ⟨0, 0⟩ hi
    dsimp only at hsf
    exact ⟨by omega, by omega⟩

/-- LP post-settlement redemption preserves `WinningSolvent` and can never exceed `totalLocked`. -/
theorem redeemLp_winning_solvent (m : MarketSide) (h : m.WinningSolvent) :
    let winAmt := m.winPool
    winAmt ≤ m.totalLocked ∧
    ({ m with
      poolPass    := 0
      poolFail    := 0
      totalLocked := m.totalLocked - winAmt }).WinningSolvent := by
  unfold MarketSide.WinningSolvent MarketSide.winPool MarketSide.sumWin at *
  by_cases ho : m.outcome = 1
  · simp only [ho, ↓reduceIte] at h ⊢
    exact ⟨by omega, by omega⟩
  · simp only [ho, ↓reduceIte] at h ⊢
    exact ⟨by omega, by omega⟩

/-- Full redemption completeness: once the LP and every trader have zero winning balances,
    `totalLocked` is guaranteed to be exact `0` (zero trapped dust, zero insolvency). -/
theorem full_redemption_zero_locked (m : MarketSide)
    (hSolvent : m.WinningSolvent)
    (hLpZero : m.winPool = 0)
    (hTradersZero : m.sumWin = 0) :
    m.totalLocked = 0 := by
  unfold MarketSide.WinningSolvent at hSolvent
  omega

end Futarchy.Proofs
