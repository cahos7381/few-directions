module

public import Directions.Rigidity.BandGapCauchyIncrement

/-!
# Choosing the most negative first variation at a point of minimum potential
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


theorem opposite_increment (a : ℂ) (hr : 0 < r) :
    ∃ h : ℂ, ‖h‖ ≤ r ∧ (h * a).re = -(r * ‖a‖) := by
  by_cases ha : a = 0
  · exact ⟨0,by simpa using hr.le,by simp [ha]⟩
  have hn := norm_ne_zero_iff.mpr ha
  refine ⟨-((r : ℂ) * (‖a‖ : ℂ)) / a,?_,?_⟩
  · rw [norm_div,norm_neg,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_nonneg (norm_nonneg a),
      mul_div_cancel_right₀ _ hn]
  · rw [div_mul_cancel₀ _ ha,← Complex.ofReal_mul,Complex.neg_re,Complex.ofReal_re]

theorem cauchy_at_minimum [IsFiniteMeasure μ] (hr : 0 < r)
    (hz : ∀ x : ℂ, LogRegular μ x) (hmin : ∀ x : ℂ, planeLog μ z ≤ planeLog μ x) :
    r * ‖truncatedCauchy μ z r‖ ≤ (∫ w, ringLog z (2*r) w ∂μ) + quadraticTail μ z r := by
  obtain ⟨h,hh,he⟩ := opposite_increment (truncatedCauchy μ z r) hr
  have hu := potential_increment_bound hr hh (hz z) (hz _)
  rw [he] at hu
  linarith [hmin (z+h)]

end BandGap

end Directions
