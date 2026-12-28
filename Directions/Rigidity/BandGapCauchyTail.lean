module

public import Directions.Rigidity.BandGapCauchyNear

/-!
# Uniformly bounded quadratic caps for the Cauchy remainder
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


/-- A bounded cap on the quadratic Taylor error for an increment of size r. -/
def quadraticCap (z : ℂ) (r : ℝ) (w : ℂ) :=
  r^2 / (max r ‖z-w‖)^2

def quadraticTail (μ : Measure ℂ) (z : ℂ) (r : ℝ) :=
  ∫ w, quadraticCap z r w ∂μ

theorem cap_nonneg (z w : ℂ) (r : ℝ) : 0 ≤ quadraticCap z r w :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cap_le_one (z w : ℂ) (hr : 0 < r) : quadraticCap z r w ≤ 1 := by
  have hd : 0 < max r ‖z-w‖ := hr.trans_le (le_max_left _ _)
  rw [quadraticCap,div_le_iff₀ (sq_pos_of_pos hd),one_mul]
  exact pow_le_pow_left₀ hr.le (le_max_left _ _) _

theorem cap_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) (hr : 0 < r) :
    Integrable (quadraticCap z r) μ := by
  have hm : Measurable (quadraticCap z r) := by unfold quadraticCap; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (cap_nonneg z w r)]
  exact cap_le_one z w hr

theorem quadratic_total (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) (hr : 0 < r) :
    quadraticTail μ z r ≤ μ.real Set.univ := by
  have h := integral_mono (cap_integrable μ z hr) (integrable_const 1)
    (fun w => cap_le_one z w hr)
  simpa only [quadraticTail,integral_const,smul_eq_mul,mul_one] using h

end BandGap

end Directions
