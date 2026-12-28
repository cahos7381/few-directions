module

public import Directions.Rigidity.BandGapCauchyTail

/-!
# Dyadic contraction of the quadratic remainder away from the central ball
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


theorem cap_scale (z w : ℂ) (hr : 0 < r) :
    quadraticCap z r w ≤ (closedBall z (2*r)).indicator (fun _ => (1 : ℝ)) w +
      (1/4 : ℝ) * quadraticCap z (2*r) w := by
  by_cases h : w ∈ closedBall z (2*r)
  · rw [Set.indicator_of_mem h]
    exact (cap_le_one z w hr).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (cap_nonneg _ _ _)))
  rw [Set.indicator_of_notMem h,zero_add]
  rw [mem_closedBall,dist_eq_norm',not_le] at h
  rw [quadraticCap,quadraticCap,max_eq_right h.le,max_eq_right (show r ≤ ‖z-w‖ by linarith)]
  exact le_of_eq (by ring)

theorem tail_scale (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) (hr : 0 < r) :
    quadraticTail μ z r ≤ μ.real (closedBall z (2*r)) +
      (1/4 : ℝ) * quadraticTail μ z (2*r) := by
  have hi := (integrable_const (μ:=μ) (1 : ℝ)).indicator
    (measurableSet_closedBall (x:=z) (ε:=2*r))
  have hj := (cap_integrable μ z (show 0 < 2*r by positivity)).const_mul (1/4)
  have h := integral_mono (cap_integrable μ z hr) (hi.add hj) (fun w => cap_scale z w hr)
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,integral_indicator_const _ measurableSet_closedBall,
    integral_const_mul,smul_eq_mul,mul_one] at h
  exact h

end BandGap

end Directions
