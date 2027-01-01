/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DobRaw
public import Lehmer31.Dobrowolski.DobParam

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField


/-- A uniform Dobrowolski bound with a specified positive constant. -/
theorem dobrowolski_explicit (q : ℂ) (hne : q≠0) (hn : ∀ n : ℕ, 0<n → q^n≠1)
    (hi : IsIntegral ℤ q) :
    let d := ((minpoly ℤ q).natDegree:ℝ)
    1/(112*17^3)*((1+Real.log (1+Real.log d))/(1+Real.log d))^3 ≤ Real.log (mass q) :=
  dob_param_explicit _ _ (dob_degree_one hi) (dob_log_nonneg hi) (dob_raw q hne hn hi)

/-- The bound applies to every nonzero algebraic integer that is not a
root of unity, in every degree. -/
theorem dobrowolski : ∃ c : ℝ, 0 < c ∧ ∀ q : ℂ, q ≠ 0 →
    (∀ n : ℕ, 0<n → q^n ≠ 1) → IsIntegral ℤ q →
    let d := ((minpoly ℤ q).natDegree:ℝ)
    c*((1+Real.log (1+Real.log d))/(1+Real.log d))^3 ≤ Real.log (mass q) :=
  ⟨1/(112*17^3),by positivity,dobrowolski_explicit⟩

theorem dob_outward {q : ℂ} (hq : 1<‖q‖) (hi : IsIntegral ℤ q) :
    let d := ((minpoly ℤ q).natDegree:ℝ)
    1/(112*17^3)*((1+Real.log (1+Real.log d))/(1+Real.log d))^3 ≤ Real.log (mass q) := by
  apply dobrowolski_explicit q (norm_pos_iff.mp (zero_lt_one.trans hq)) _ hi
  intro n hn he
  have hu := one_lt_pow₀ hq hn.ne'
  rw [←norm_pow,he,norm_one] at hu
  exact hu.false

theorem dob_simple {q : ℂ} (hq : 1<‖q‖) (hi : IsIntegral ℤ q) :
    let d := ((minpoly ℤ q).natDegree:ℝ)
    1/(112*17^3)/(1+Real.log d)^3 ≤ Real.log (mass q) := by
  intro d
  have hd : 0≤Real.log d := Real.log_nonneg (dob_degree_one hi)
  have hy := Real.log_nonneg (le_add_of_nonneg_right hd)
  have h₁ : 1≤(1+Real.log (1+Real.log d))^3 :=
    one_le_pow₀ (le_add_of_nonneg_right hy)
  apply le_trans _ (dob_outward hq hi)
  rw [div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₁)
    (pow_nonneg (by linarith : 0 ≤ 1+Real.log d) _)

end ComplexGap


end Directions.Critical
