module

public import Directions.Rigidity.BandGapVariableDistance

/-!
# Outside the observer disk the soft kernel is unmodified and has quadratic variation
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


theorem soft_far_range (hp : p ∈ E) (hx : ‖x-p‖ ≤ d) (he : ε ≤ d)
    (hy : 2*d ≤ ‖p-y‖) : s ε E y ≤ ‖x-y‖ ∧ ‖p-y‖ ≤ 2*‖x-y‖ := by
  have h₀ := infDist_le_dist_of_mem (x:=y) hp
  rw [dist_comm,dist_eq_norm] at h₀
  have h₁ := dist_triangle p x y
  rw [dist_comm p x,dist_eq_norm,dist_eq_norm,dist_eq_norm] at h₁
  exact ⟨max_le (by linarith) (by linarith),by linarith⟩

theorem far_difference (hd : 0 < d) (hx : ‖x-p‖ ≤ d)
    (hy : 2*d ≤ ‖p-y‖) (hh : ‖p-y‖ ≤ 2*‖x-y‖) :
    d * ‖(x-y)⁻¹ - (p-y)⁻¹‖ ≤ quadraticCap p (2*d) y := by
  have h₁ : 0 < ‖p-y‖ := by linarith
  have h₂ : 0 < ‖x-y‖ := by linarith
  have hv : (x-y)⁻¹ - (p-y)⁻¹ = (p-x) / ((x-y)*(p-y)) := by
    have hn := norm_pos_iff.mp h₁
    have hm := norm_pos_iff.mp h₂
    field_simp
    ring
  rw [hv,norm_div,norm_mul,norm_sub_rev p,quadraticCap,max_eq_right hy,← mul_div_assoc,
    div_le_div_iff₀ (mul_pos h₂ h₁) (sq_pos_of_pos h₁)]
  have hu := mul_le_mul_of_nonneg_left hx hd.le
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ d*d*‖p-y‖ by positivity)
  nlinarith [show 0 ≤ d*d*‖p-y‖*‖x-y‖ by positivity]

end BandGap

end Directions
