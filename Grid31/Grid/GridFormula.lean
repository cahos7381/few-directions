/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridLevels
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Exact threshold and an absolute error estimate. -/

theorem height_card {N j : ℕ} :
    j < count N ↔ (2*positive j-1).toNat ≤ Nat.sqrt (24*N+1) := by
  rw [lt_count,Nat.le_sqrt']
  have hh := height_pos j
  have hp := positive_ge j
  have hi : (((2*positive j-1).toNat:ℕ):ℤ) = 2*positive j-1 :=
    Int.toNat_of_nonneg (by omega)
  have he : (2*positive j-1)^2 = 24*level j+1 := by
    unfold height at hh
    linear_combination 4*hh
  have hcast : ((2*positive j-1).toNat)^2 ≤ 24*N+1 ↔
      (((2*positive j-1).toNat:ℤ))^2 ≤ 24*(N:ℤ)+1 := by norm_cast
  rw [hcast,hi,he]
  omega

/-- Floor formula with integer square root. -/
theorem count_formula (N : ℕ) :
    count N = (2*((1+Nat.sqrt (24*N+1))/2)+1)/3 := by
  have ht (j : ℕ) : j < count N ↔ j < (2*((1+Nat.sqrt (24*N+1))/2)+1)/3 := by
    rw [height_card,positive]
    omega
  have := ht (count N)
  have := ht ((2*((1+Nat.sqrt (24*N+1))/2)+1)/3)
  omega

theorem level_lower (j : ℕ) : 3*(j:ℤ)^2 ≤ 8*level j := by
  have he := height_pos j
  unfold height at he
  have h : 3*(j:ℤ)+2 ≤ 2*positive j := by unfold positive;omega
  have hh := sq_le_sq' (show -(2*positive j-1) ≤ 3*(j:ℤ)+1 by omega)
    (show 3*(j:ℤ)+1 ≤ 2*positive j-1 by omega)
  nlinarith

theorem count_sq (N : ℕ) :
    3*(2*count N-2)^2 ≤ 32*N ∧ 32*N < 3*(2*count N+2)^2 := by
  have hp := count_pos N
  have hl := level_lower (count N-1)
  have hu := level_upper (count N)
  have ha : level (count N-1) ≤ (N:ℤ) := lt_count.mp (by omega)
  have hb : (N:ℤ) < level (count N) := count_le.mp le_rfl
  have he : ((count N-1:ℕ):ℤ) = (count N:ℤ)-1 := by omega
  rw [he] at hl
  have hr : ((2*count N-2:ℕ):ℤ) = 2*(count N:ℤ)-2 := by omega
  constructor
  · have : 3*((2*count N-2:ℕ):ℤ)^2 ≤ 32*(N:ℤ) := by rw [hr];nlinarith
    exact_mod_cast this
  · have : 32*(N:ℤ) < 3*(2*(count N:ℤ)+2)^2 := by nlinarith
    exact_mod_cast this

/-- The error from the leading term is bounded by two for every N. -/
theorem count_error (N : ℕ) :
    |(2*(count N:ℝ)) - (4*Real.sqrt 6/3)*Real.sqrt N| ≤ 2 := by
  have hh := count_sq N
  have ho : 2 ≤ 2*count N := by have := count_pos N;omega
  have ht : 3*(2*(count N:ℝ)-2)^2 ≤ 32*(N:ℝ) := by
    have hv : 3*((2*count N-2:ℕ):ℝ)^2 ≤ 32*(N:ℝ) := by exact_mod_cast hh.1
    rw [Nat.cast_sub ho] at hv
    push_cast at hv
    exact hv
  have hu : 32*(N:ℝ) < 3*(2*(count N:ℝ)+2)^2 := by exact_mod_cast hh.2
  let r := 4*Real.sqrt 6/3*Real.sqrt N
  have he : 3*r^2 = 32*(N:ℝ) := by
    unfold r
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),
      Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  have hr : 0 ≤ r := by unfold r;positivity
  have h₁ : r ≤ 2*(count N:ℝ)+2 :=
    le_of_sq_le_sq (by linarith only [he,hu]) (by positivity)
  have h₂ : 2*(count N:ℝ)-2 ≤ r :=
    le_of_sq_le_sq (by linarith only [he,ht]) hr
  change |2*(count N:ℝ)-r| ≤ 2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Directions.Grid
