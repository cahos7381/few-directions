module

public import Directions.Rigidity.BandGapVariableCompare

/-!
# Integrated comparison of a regularized gradient with a nearest-site Cauchy truncation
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


theorem gradient_total (μ : Measure ℂ) [IsFiniteMeasure μ]
    (he : 0 < ε) (E : Set ℂ) (x : ℂ) :
    ‖softGradient μ ε E x‖ ≤ (6 / softScale ε E x) * μ.real Set.univ := by
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (fun y => soft_kernel_bound he E x y))

theorem gradient_compare (μ : Measure ℂ) [IsFiniteMeasure μ] (he : 0 < ε) (hp : p ∈ E)
    (hx : ‖x-p‖ ≤ d) (hd : d = softScale ε E x) :
    d * ‖softGradient μ ε E x - truncatedCauchy μ p (2*d)‖ ≤
      6 * quadraticTail μ p (2*d) := by
  have h₀ : 0 < d := hd.symm ▸ soft_scale_pos he E x
  have h₁ : 0 < 2*d := by positivity
  have hi := soft_kernel_integrable μ he E x
  have hj := cut_cauchy_integrable μ p h₁
  have hk := cap_integrable μ p h₁
  rw [softGradient,truncatedCauchy,← integral_sub hi hj]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) h₀.le).trans ?_
  rw [quadraticTail,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((hi.sub hj).norm.const_mul _) (hk.const_mul _)
    (soft_kernel_compare he hp hx hd)

theorem gradient_scale (μ : Measure ℂ) [IsFiniteMeasure μ] (he : 0 < ε) (hp : p ∈ E)
    (hx : ‖x-p‖ ≤ d) (hd : d = softScale ε E x) :
    ‖softGradient μ ε E x‖ ≤
      6 * quadraticTail μ p (2*d) / d + ‖truncatedCauchy μ p (2*d)‖ := by
  have h₀ : 0 < d := hd.symm ▸ soft_scale_pos he E x
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
  rw [le_div_iff₀ h₀,mul_comm]
  exact gradient_compare μ he hp hx hd

end BandGap

end Directions
