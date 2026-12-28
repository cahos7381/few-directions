module

public import Directions.Reduction.BandGapKernelResidual

/-!
# An affine angular convolution would force a circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable {A : ℂ} {R : ℝ}

theorem residual_ae (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hz : (∫ z, z ∂μ) = 0) (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (hA : ∀ᵐ p ∂μ, 2 * angleMean μ p = A) :
    ∀ᵐ p ∂μ, ∀ᵐ z ∂μ, z + code (p-z) * conj p = 0 := by
  have hpos : 0 ≤ᵐ[μ] mirrorForm μ A := by
    filter_upwards [hA] with p hp
    change 0 ≤ mirrorForm μ A p
    rw [← residual_integral hb hz hp]
    exact integral_nonneg fun z => sq_nonneg _
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hpos (form_integrable hb A)).mp
    (form_zero hb hi A)
  filter_upwards [hA, hzero] with p hp h0
  have he := (residual_integral hb hz hp).trans h0
  have hn : 0 ≤ᵐ[μ] (fun z => ‖z + code (p-z) * conj p‖ ^ 2) :=
    Eventually.of_forall fun z => sq_nonneg _
  have hr := (integral_eq_zero_iff_of_nonneg_ae hn (residual_integrable hb p)).mp he
  filter_upwards [hr] with z h
  simpa using h

theorem same_norm_ae (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hz : (∫ z, z ∂μ) = 0) (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (hA : ∀ᵐ p ∂μ, 2 * angleMean μ p = A) :
    ∀ᵐ p ∂μ, ∀ᵐ z ∂μ, ‖z‖ = ‖p‖ := by
  filter_upwards [residual_ae hb hz hi hA] with p hp
  filter_upwards [hp, μ.ae_ne p] with z h hn
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rwa [norm_neg, norm_mul, code_norm (sub_ne_zero.mpr hn.symm), one_mul, norm_conj] at he

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
/-- A point of the support is contained in every closed set of full measure. -/
theorem full_closed {s : Set ℂ} {p : ℂ}
    (hp : ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (hs : IsClosed s) (hμ : ∀ᵐ z ∂μ, z ∈ s) : p ∈ s := by
  by_contra h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds h)
  exact (hp r hr).ne' (measure_mono_null hb (ae_iff.mp hμ))

theorem no_linear_spin {S : Set ℂ} {B C : ℂ}
    (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hz : (∫ z, z ∂μ) = 0)
    (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p)
    (hl : ∀ z ∈ S, spinMean μ z = A * z + B * conj z + C) : False := by
  have hA : ∀ᵐ p ∂μ, 2 * angleMean μ p = A :=
    ht.mono fun p hp => angle_of_linear hb hl hp.1 hp.2
  obtain ⟨p, ⟨_, htwo⟩, hcircle⟩ := (ht.and (same_norm_ae hb hz hi hA)).exists
  refine circle_not_two (fun z h => ?_) htwo
  exact full_closed (s := {w | ‖w‖ = ‖p‖}) (hs z h)
    (isClosed_eq continuous_norm continuous_const) hcircle

end BandGap

end Directions
