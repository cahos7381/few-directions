module

public import Directions.Rigidity.BandGapVariableData

/-!
# Uniform bounds on the quartic soft kernel and agreement at the matching radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}


theorem soft_inside_factor (hr : 0 < r) (hh : ‖h‖ ≤ r) :
    0 ≤ 2/r^2 - ‖h‖^2/r^4 := by
  rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg h) hh 2) (sq_nonneg r)
  linarith [show 0 < r^4 by positivity]

theorem soft_inside_size (hr : 0 < r) (hh : ‖h‖ ≤ r) :
    ‖softCauchy r h‖ ≤ 2/r := by
  rw [softCauchy,ite_eq_left hh,norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (soft_inside_factor hr hh)]
  have hu : 2/r^2 - ‖h‖^2/r^4 ≤ 2/r^2 := sub_le_self _ (by positivity)
  refine (mul_le_mul hh hu (soft_inside_factor hr hh) hr.le).trans_eq ?_
  field_simp

theorem soft_cauchy_size (hr : 0 < r) (h : ℂ) :
    ‖softCauchy r h‖ ≤ 2 / max ‖h‖ r := by
  rcases le_or_gt ‖h‖ r with hh|hh
  · rw [max_eq_right hh]
    exact soft_inside_size hr hh
  rw [max_eq_left hh.le,softCauchy,ite_eq_right hh.not_ge,norm_inv,← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) (norm_nonneg _)

theorem soft_cauchy_far (hr : 0 < r) (hh : r ≤ ‖h‖) :
    softCauchy r h = h⁻¹ := by
  rcases hh.eq_or_lt with he|he
  · rw [softCauchy,ite_eq_left he.ge,← he,Complex.inv_def h,Complex.normSq_eq_norm_sq,← he]
    congr 2
    field_simp
    ring
  · rw [softCauchy,ite_eq_right he.not_ge]

end BandGap

end Directions
