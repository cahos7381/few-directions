module

public import Directions.Reduction.BandGapKernelMirror

/-!
# The isotropic moment cancellation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

def momentTwo (μ : Measure ℂ) : ℝ := ∫ z, ‖z‖ ^ 2 ∂μ

/-- The centered quadratic form which will coincide with the mean squared residual. -/
def mirrorForm (μ : Measure ℂ) (A p : ℂ) : ℝ :=
  momentTwo μ - ‖p‖ ^ 2 + (A * conj p ^ 2).re

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {R : ℝ}

theorem bounded_integrable (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    Integrable (fun z => z) μ :=
  Integrable.of_bound measurable_id.aestronglyMeasurable R hb

theorem square_integrable (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    Integrable (fun z => ‖z‖ ^ 2) μ := by
  refine Integrable.of_bound (continuous_id.norm.pow 2).aestronglyMeasurable (R^2) ?_
  filter_upwards [hb] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  gcongr

theorem conj_square_integrable (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    Integrable (fun z => conj z ^ 2) μ := by
  refine Integrable.of_bound (continuous_conj.pow 2).aestronglyMeasurable (R^2) ?_
  filter_upwards [hb] with z hz
  rw [norm_pow, norm_conj]
  gcongr

omit [IsProbabilityMeasure μ] in
theorem re_integrable {f : ℂ → ℂ} (hf : Integrable f μ) :
    Integrable (fun z => (f z).re) μ := hf.re

omit [IsProbabilityMeasure μ] in
theorem re_integral {f : ℂ → ℂ} (hf : Integrable f μ) :
    (∫ z, (f z).re ∂μ) = (∫ z, f z ∂μ).re := integral_re hf

theorem form_integrable (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (A : ℂ) :
    Integrable (mirrorForm μ A) μ :=
  ((integrable_const _).sub (square_integrable hb)).add
    (re_integrable ((conj_square_integrable hb).const_mul A))

theorem form_zero (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hi : (∫ z, z ^ 2 ∂μ) = 0) (A : ℂ) :
    (∫ p, mirrorForm μ A p ∂μ) = 0 := by
  have hc : (∫ z, conj z ^ 2 ∂μ) = 0 := by
    simp_rw [← map_pow, integral_conj, hi, map_zero]
  have hf := (conj_square_integrable hb).const_mul A
  unfold mirrorForm
  rw [integral_add ((integrable_const _).sub' (square_integrable hb)) (re_integrable hf),
    integral_sub (integrable_const _) (square_integrable hb), re_integral hf, integral_const_mul, hc]
  simp [momentTwo]

end BandGap

end Directions
