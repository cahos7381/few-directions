module

public import Directions.Rigidity.BandGapCauchyIterate

/-!
# Elementary logarithmic perturbation estimates for near and far sources
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


theorem log_perturbation (a : ℂ) (ha : 1+a ≠ 0) :
    Real.log ‖1+a‖ ≤ a.re + ‖a‖^2 := by
  have hp := norm_pos_iff.mpr ha
  have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos hp)
  rw [Real.log_pow,Nat.cast_ofNat,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_one,one_mul,Complex.conj_re,Complex.normSq_eq_norm_sq] at h
  linarith [sq_nonneg ‖a‖]

theorem log_far_bound (h₁ : b ≠ 0) (h₂ : b+h ≠ 0) (hh : ‖h‖ ≤ r) :
    Real.log ‖b+h‖ - Real.log ‖b‖ ≤ (h * b⁻¹).re + r^2 / ‖b‖^2 := by
  have he : 1 + h * b⁻¹ = (b+h)/b := by
    rw [add_div,div_self h₁,div_eq_mul_inv]
  have hb := log_perturbation _ (he.symm ▸ div_ne_zero h₂ h₁)
  rw [he,norm_div,Real.log_div (norm_ne_zero_iff.mpr h₂) (norm_ne_zero_iff.mpr h₁),
    norm_mul,norm_inv,← div_eq_mul_inv ‖h‖ ‖b‖,div_pow] at hb
  refine hb.trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg h) hh _) (sq_nonneg _)

theorem log_near_bound (hb : ‖b‖ < r) (h₂ : b+h ≠ 0) (hh : ‖h‖ ≤ r) :
    Real.log ‖b+h‖ ≤ Real.log (max (2*r) ‖b‖) := by
  apply Real.log_le_log (norm_pos_iff.mpr h₂)
  exact (norm_add_le b h).trans ((show ‖b‖ + ‖h‖ ≤ 2*r by linarith).trans (le_max_left _ _))

end BandGap

end Directions
