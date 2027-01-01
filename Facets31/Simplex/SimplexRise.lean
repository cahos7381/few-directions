/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

/-- The continuous multiset coefficient, rising factorial divided by factorial. -/
def rise (d : ℕ) (x : ℝ) : ℝ := (ascPochhammer ℝ d).eval x / d.factorial

@[simp] theorem rise_zero (x : ℝ) : rise 0 x = 1 := by simp [rise]

@[simp] theorem rise_one (x : ℝ) : rise 1 x = x := by simp [rise]

@[simp] theorem rise_at_one (d : ℕ) : rise d 1 = 1 := by
  have hp : (d.factorial : ℝ) ≠ 0 := by positivity
  simp [rise, ascPochhammer_eval_one, hp]

theorem rise_nat (d n : ℕ) : rise d (n + 1) = (Nat.choose (n + d) d : ℝ) := by
  unfold rise
  rw [← Nat.cast_succ, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hp : (d.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem rise_succ (d : ℕ) (x : ℝ) :
    (d + 1 : ℝ) * rise (d+1) x = (x+d) * rise d x := by
  unfold rise
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem rise_next (d : ℕ) (x : ℝ) :
    x * rise d (x+1) = (x+d) * rise d x := by
  unfold rise
  rw [← mul_div_assoc, ascPochhammer_eval_succ]
  ring

theorem rise_step (d : ℕ) (x : ℝ) :
    (d + 1 : ℝ) * rise (d+1) x = x * rise d (x+1) := by
  rw [rise_succ, rise_next]

theorem rise_diff (d : ℕ) (x : ℝ) :
    rise (d+1) (x+1) - rise (d+1) x = rise d (x+1) := by
  apply mul_left_cancel₀ (show (d+1 : ℝ) ≠ 0 by positivity)
  rw [mul_sub, rise_succ, rise_step]
  ring

theorem rise_pos (d : ℕ) (hx : 0 < x) : 0 < rise d x :=
  div_pos (ascPochhammer_pos d x hx) (by positivity)

theorem rise_lt (hd : 0 < d) (hx : 0 < x) (hxy : x < y) : rise d x < rise d y := by
  induction d, hd using Nat.le_induction with
  | base => simpa
  | succ d hd ih =>
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ d + 1 by positivity)
    rw [rise_succ, rise_succ]
    exact mul_lt_mul (by linarith) ih.le (rise_pos d hx) (by linarith)

theorem rise_le (d : ℕ) (hx : 0 < x) (hxy : x ≤ y) : rise d x ≤ rise d y := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  by_cases hd : 0 < d
  · exact (rise_lt hd hx h).le
  rw [Nat.eq_zero_of_not_pos hd, rise_zero, rise_zero]

theorem rise_le_iff (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    rise d x ≤ rise d y ↔ x ≤ y :=
  ⟨fun h => le_of_not_gt fun h' => (rise_lt hd hy h').not_ge h, rise_le d hx⟩

theorem le_rise (hd : 0 < d) (hx : 1 ≤ x) : x ≤ rise d x := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d _ ih =>
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d + 1 by positivity)
    rw [rise_succ]
    exact mul_le_mul (by linarith) ih (by linarith) (by linarith)

theorem exists_rise (hd : 0 < d) (hx : 1 ≤ x) : ∃ y, 1 ≤ y ∧ rise d y = x := by
  have hc : Continuous (rise d) := by
    suffices hc : ∀ j, Continuous (fun t : ℝ => (ascPochhammer ℝ j).eval t) from
      (hc d).div_const _
    intro j
    induction j with
    | zero => simp only [ascPochhammer_zero, Polynomial.eval_one]; exact continuous_const
    | succ j ih =>
      simp only [ascPochhammer_succ_eval]
      exact ih.mul (continuous_id.add continuous_const)
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc hx hc.continuousOn
    (show x ∈ Set.Icc (rise d 1) (rise d x) from
      ⟨by simpa using hx, le_rise hd hx⟩)
  exact ⟨y, hy.1, e⟩

theorem pow_le_rise (d : ℕ) (hx : 0 < x) : x^d ≤ d.factorial * rise d x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm (_+1),
      mul_assoc, rise_succ]
    calc
      _ ≤ (d.factorial * rise d x) * (x + d) :=
        mul_le_mul ih (by simp) hx.le (mul_nonneg (by positivity) (rise_pos d hx).le)
      _ = _ := by ring

end Simplex

end ComplexGap


end Directions.Critical
