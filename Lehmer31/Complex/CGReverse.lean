/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGAsymptotic
public import Lehmer31.Complex.CGPrice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! A unit interval on the baseline and three off-line points suffice. -/

def TestBound (C : ℝ) : Prop :=
  ∀ (q : ℂ) (A : Finset ℂ), 1<‖q‖ → 0∈A → 1∈A →
    (A.card:ℝ) ≤ C * excess A (triangle q) * (1+Real.log (1+A.card:ℝ))

def TriangleGap : Prop := ∃ C : ℝ, 0<C ∧ TestBound C

theorem restrict_direction (h : DirectionGap) : TriangleGap := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun q A hq h₀ h₁ => ?_⟩
  have ha : 2≤A.card := one_lt_card.mpr ⟨0,h₀,1,h₁,zero_ne_one⟩
  refine (h _ _ (triangle_active hq) ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [cost,triangle_card hq]
  exact add_le_add_right (Real.log_le_log (by positivity) (by push_cast;linarith)) _

theorem sharp_test {C : ℝ} (hC : 0<C) (h : TestBound C) {q : ℂ}
    (hq : 1<‖q‖) (hi : IsIntegral ℤ q) : 1 ≤ C * Real.log (mass q) := by
  apply ge_of_tendsto ((ceilingRate_tendsto q).const_mul C)
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨A,h₀,h₁,hl,hu,he⟩ := witness hq hn
  exact lower_rate hn hl (tower_upper hi hn hu) he hC (h q A hq h₀ h₁)

theorem reciprocal_constant {C : ℝ} (hC : 0<C) (h : TestBound C) :
    PolynomialBound (Real.exp (1/C)) := by
  apply expanding_iff_polynomial.mp
  intro q hq hi
  rw [← Real.le_log_iff_exp_le (mass_positive hi),div_le_iff₀ hC,mul_comm]
  exact sharp_test hC h hq hi

theorem lehmer_of_triangle (h : TriangleGap) : Lehmer := by
  obtain ⟨C,hC,h⟩ := h
  exact lehmer_iff_polynomial.mpr ⟨_,Real.one_lt_exp_iff.mpr (by positivity),
    reciprocal_constant hC h⟩

end ComplexGap

end Directions.Critical
