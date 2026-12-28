module

public import Directions.Rigidity.BandGapVariableFar

/-!
# The pointwise soft-to-hard kernel comparison and integrability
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


theorem soft_kernel_compare (he : 0 < ε) (hp : p ∈ E)
    (hx : ‖x-p‖ ≤ d) (hd : d = softScale ε E x) (y : ℂ) :
    d * ‖softCauchy (s ε E y) (x-y) - cutCauchy p (2*d) y‖ ≤
      6 * quadraticCap p (2*d) y := by
  have h₀ := hd.symm ▸ soft_scale_pos he E x
  have h₁ : ε ≤ d := hd.symm ▸ (show ε ≤ softScale ε E x from le_max_left _ _)
  unfold cutCauchy
  split
  next hy =>
    obtain ⟨ha,hb⟩ := soft_far_range hp hx h₁ hy
    rw [soft_cauchy_far (soft_radius_pos he E y) ha]
    exact (far_difference h₀ hx hy hb).trans
      (le_mul_of_one_le_left (cap_nonneg _ _ _) (by norm_num))
  next hy =>
    rw [sub_zero,quadraticCap,max_eq_left (not_le.mp hy).le,div_self (by positivity),mul_one,hd]
    exact soft_scaled_bound he E x y

theorem soft_kernel_bound (he : 0 < ε) (E : Set ℂ) (x y : ℂ) :
    ‖softCauchy (s ε E y) (x-y)‖ ≤ 6 / softScale ε E x := by
  rw [le_div_iff₀ (soft_scale_pos he E x),mul_comm]
  exact soft_scaled_bound he E x y

theorem soft_kernel_measurable (ε : ℝ) (E : Set ℂ) (x : ℂ) :
    Measurable (fun y => softCauchy (s ε E y) (x-y)) := by
  have hs : Measurable (s ε E) :=
    (continuous_const.max ((continuous_infDist_pt E).div_const 2)).measurable
  unfold softCauchy
  apply Measurable.ite (measurableSet_le (by fun_prop) hs)
  · fun_prop
  · fun_prop

theorem soft_kernel_integrable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (he : 0 < ε) (E : Set ℂ) (x : ℂ) :
    Integrable (fun y => softCauchy (s ε E y) (x-y)) μ := by
  exact Integrable.of_bound (soft_kernel_measurable ε E x).aestronglyMeasurable _
    (ae_of_all _ (fun y => soft_kernel_bound he E x y))

end BandGap

end Directions
