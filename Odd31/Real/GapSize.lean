/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapTower
public import Lehmer31.Digits.Garsia
public import Odd31.Boundary.BoundaryDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! Explicit size and exponential rate of the tower. -/

open Boundary.Words

theorem mass_one (q : ℝ) : 1 ≤ mass q := by
  apply Multiset.one_le_prod
  intro a ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  exact le_max_left _ _

def degreeFactor (q : ℝ) := 1 + 4*(((minpoly ℤ q).natDegree):ℝ)

theorem tower_upper {q : ℝ} (hi : IsIntegral ℤ q) {n k : ℕ}
    (hn : 2≤n) (hk : k ≤ n*(digits (n^3) q n).card) :
    1+Real.log (1+k:ℝ) ≤ 1+Real.log 3+degreeFactor q * Real.log n + n*Real.log (mass q) := by
  let d := (minpoly ℤ q).natDegree
  have h₀ : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have h₁ : 0<(n:ℝ) := by linarith
  have hm := mass_positive hi
  have hd := digits_bound_all q hi (n^3) n
  rw [Nat.cast_pow,←pow_succ'] at hd
  let Z := ((n:ℝ)^4)^d * mass q ^ n
  have hz : 1≤Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ h₀))
    (one_le_pow₀ (mass_one q))
  have hv : (k:ℝ) ≤ (n:ℝ)*(1+Z) := by
    have he : (k:ℝ) ≤ (n:ℝ)*((digits (n^3) q n).card:ℝ) := by exact_mod_cast hk
    exact he.trans (mul_le_mul_of_nonneg_left hd h₁.le)
  have ht : 1+(k:ℝ) ≤ 3*n*Z := by nlinarith
  apply (add_le_add_right (Real.log_le_log (by positivity) ht) 1).trans
  unfold Z degreeFactor
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) h₁.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  unfold d
  push_cast
  exact le_of_eq (by ring)

end MeasureGrowth

end Directions.Critical
