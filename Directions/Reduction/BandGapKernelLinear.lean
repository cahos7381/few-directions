module

public import Directions.Reduction.BandGapKernelTangent

/-!
# Two independent limiting directions determine the linear coefficient
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsFiniteMeasure μ] [NullSingletonClass μ]
variable {S : Set ℂ} {A C B p e : ℂ} {R : ℝ}

theorem spin_linear_secant (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hs : ∀ z ∈ S, spinMean μ z = A * z + B * conj z + C)
    (hp : p ∈ S) (he : SecantLimit S p e) :
    A * e + B = e * (angleMean μ p + angleMean μ p) -
      ∫ z, code (p-z) * code (p-z) ∂μ := by
  obtain ⟨x, hS, hx, hxp, hxe⟩ := he
  apply tendsto_nhds_unique _ (spin_directional (μ := μ) hx hxp hxe)
  refine Tendsto.congr' (Eventually.of_forall fun n => ?_) ((hxe.const_mul A).add_const B)
  dsimp only
  rw [integral_div, integral_sub (spin_integrable hb _) (spin_integrable hb _)]
  change A * code (x n - p) + B = (spinMean μ (x n) - spinMean μ p) / _
  have hn : conj (x n - p) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr (hx n)
  rw [hs _ (hS n), hs _ hp, eq_div_iff hn, add_mul, mul_assoc, code_cancel, map_sub]
  ring

theorem angle_of_linear (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hs : ∀ z ∈ S, spinMean μ z = A * z + B * conj z + C)
    (hp : p ∈ S) (hl : TwoLimits S p) : 2 * angleMean μ p = A := by
  obtain ⟨e, f, hef, he, hf⟩ := hl
  apply mul_left_cancel₀ (sub_ne_zero.mpr hef)
  linear_combination spin_linear_secant hb hs hp hf - spin_linear_secant hb hs hp he

end BandGap

end Directions
