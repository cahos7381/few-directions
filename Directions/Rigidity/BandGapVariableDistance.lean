module

public import Directions.Rigidity.BandGapVariableSize

/-!
# Comparison between the variable source radius and the observer truncation scale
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


/-- The truncation scale at the observer x. The source y uses half its own
distance to E, with the same lower cutoff ε. -/
def softScale (ε : ℝ) (E : Set ℂ) (x : ℂ) := max ε (infDist x E)

theorem soft_scale_pos (he : 0 < ε) (E : Set ℂ) (x : ℂ) :
    0 < softScale ε E x := he.trans_le (le_max_left _ _)

theorem soft_radius_pos (he : 0 < ε) (E : Set ℂ) (x : ℂ) :
    0 < s ε E x := he.trans_le (le_max_left _ _)

theorem soft_scale_le (he : 0 < ε) (E : Set ℂ) (x y : ℂ) :
    softScale ε E x ≤ 3 * max ‖x-y‖ (s ε E y) := by
  have h₀ : ε ≤ s ε E y := le_max_left _ _
  have h₁ : infDist y E / 2 ≤ s ε E y := le_max_right _ _
  have h₂ := infDist_le_infDist_add_dist (s:=E) (x:=x) (y:=y)
  rw [dist_eq_norm] at h₂
  have hm := le_max_right ‖x-y‖ (s ε E y)
  have hn := le_max_left ‖x-y‖ (s ε E y)
  exact max_le (by linarith) (by linarith)

theorem soft_scaled_bound (he : 0 < ε) (E : Set ℂ) (x y : ℂ) :
    softScale ε E x * ‖softCauchy (s ε E y) (x-y)‖ ≤ 6 := by
  have hm : 0 < max ‖x-y‖ (s ε E y) := (soft_radius_pos he E y).trans_le (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left (soft_cauchy_size (soft_radius_pos he E y) (x-y))
    (soft_scale_pos he E x).le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hm]
  linarith [soft_scale_le he E x y]

end BandGap

end Directions
