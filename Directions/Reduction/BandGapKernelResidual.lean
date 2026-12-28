module

public import Directions.Reduction.BandGapKernelMoment

/-!
# The mean squared residual is a centered quadratic form
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {R : ℝ}

omit [NullSingletonClass μ] in
theorem residual_integrable (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (p : ℂ) :
    Integrable (fun z => ‖z + code (p-z) * conj p‖ ^ 2) μ := by
  have hc := ((bounded_integrable hb).add ((angle_integrable μ p).mul_const (conj p))).norm
  refine Integrable.of_bound (hc.aestronglyMeasurable.pow 2) ((R + ‖p‖)^2) ?_
  filter_upwards [hb] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hd := (norm_add_le z (code (p-z) * conj p))
  rw [norm_mul, norm_conj] at hd
  exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (add_le_add hz
    (by simpa using mul_le_mul_of_nonneg_right (code_bound (p-z)) (norm_nonneg p)))) 2

theorem residual_integral (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hz : (∫ z, z ∂μ) = 0)
    {A p : ℂ} (hA : 2 * angleMean μ p = A) :
    (∫ z, ‖z + code (p-z) * conj p‖ ^ 2 ∂μ) = mirrorForm μ A p := by
  have h₁ := (square_integrable hb).sub' (integrable_const (‖p‖^2))
  have h₂ := (bounded_integrable hb).mul_const (conj p)
  have h₃ := (angle_integrable μ p).mul_const (conj p ^ 2)
  have h₄ := (re_integrable h₂).const_mul 2
  have h₅ := (re_integrable h₃).const_mul 2
  calc
    _ = ∫ z, ‖z‖ ^ 2 - ‖p‖ ^ 2 + 2 * (z * conj p).re +
        2 * (code (p-z) * conj p ^ 2).re ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [μ.ae_ne p] with z h
      exact mirror_square h
    _ = _ := by
      have ha : Integrable (fun z => ‖z‖ ^ 2 - ‖p‖ ^ 2 + 2 * (z * conj p).re) μ := h₁.add h₄
      rw [integral_add ha h₅, integral_add h₁ h₄, integral_sub (square_integrable hb)
        (integrable_const _), integral_const_mul, integral_const_mul, re_integral h₂,
        re_integral h₃, integral_mul_const, integral_mul_const, hz, mirrorForm, ← hA]
      simp [angleMean, momentTwo, mul_assoc]

end BandGap

end Directions
