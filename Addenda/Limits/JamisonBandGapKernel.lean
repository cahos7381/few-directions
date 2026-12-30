module

public import Directions.Reduction.BandGapKernelPower

/-!
# The angular convolution obstruction and the endpoint power law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable {P : ℕ → Finset ℂ} {S : Set ℂ} {B : ℝ}

/-- An affine angular convolution conflicts with two distinct limiting secant directions. -/
theorem jamison_band_spin {R : ℝ} {A B C : ℂ}
    (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hz : (∫ z, z ∂μ) = 0)
    (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p)
    (hl : ∀ z ∈ S, spinMean μ z = A * z + B * conj z + C) : False :=
  BandGap.no_linear_spin hb hz hi hs ht hl

/-- All sufficiently late samples have a common positive slack. -/
theorem jamison_band_slack (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ᶠ i in atTop, ¬ Tight (P i) (a:ℝ)⁻¹ :=
  BandGap.uniform_slack hl hp hn hdiam hs ht

/-- Power-law anti-concentration including the limiting equality case. -/
theorem jamison_band_endpoint (hg : ∀ i, General (P i)) (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) :=
  BandGap.endpoint_power hg hl hp hn hdiam hs ht hm

end Directions
