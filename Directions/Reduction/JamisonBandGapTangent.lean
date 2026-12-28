module

public import Directions.Reduction.BandGapTangentLines

/-!
# Observation fibers and power-law anti-concentration for point sets without a chief curve
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ} {K : Set (ℂ × ℂ)}
variable {κ : (ℂ × ℂ) → Measure ℂ} {ν : Measure (ℂ × ℂ)}

/-- The no-chief-curve hypothesis prevents exact reconstruction of an endpoint
on a positive-measure compact set from its observer and direction. -/
theorem jamison_band_observer [NullSingletonClass μ]
    (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card) (hc : ∀ i, ¬ Chief (P i) 2) :
    NoReconstruction μ :=
  BandGap.no_reconstruction hl hp hn hdiam hg hsize hm hc

/-- In each compact set, almost every pair off the diagonal has arbitrarily
close distinct targets giving exactly the same direction to the same observer. -/
theorem jamison_band_recurrence (hn : NoReconstruction μ) (hk : IsCompact K) :
    ∀ᵐ e ∂μ.prod μ, e ∈ K → e.1 ≠ e.2 → Recurrent K e :=
  BandGap.recurrent_ae hn hk

/-- For any conditional law the compact graph criterion is equivalent to
almost sure absence of atoms on the observation fibers. -/
theorem jamison_band_law [NullSingletonClass μ] (h : ViewLaw μ ν κ) :
    (∀ᵐ u ∂ν, NullSingletonClass (κ u)) ↔ NoReconstruction μ :=
  BandGap.law_iff h

/-- Two different limiting secant directions from atomless conditional laws. -/
theorem jamison_band_two_limits [NullSingletonClass μ]
    (hl : EmpiricalLimit P μ) (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (h : ViewLaw μ ν κ) (ha : ∀ᵐ u ∂ν, NullSingletonClass (κ u)) :
    ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p :=
  BandGap.two_limits_of_law hl hn hdiam h ha

/-- A line of positive mass would be observable from its complement. -/
theorem jamison_band_line [NullSingletonClass μ] (ho : NoReconstruction μ)
    (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B)
    (hz : (∫ z, z ∂μ) = 0) (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (p d : ℂ) : μ (rayLine p d) = 0 :=
  BandGap.line_null ho hb hz hi p d

/-- From finite combinatorial unpredictability to the endpoint power law. -/
theorem jamison_band_prediction_power [NullSingletonClass μ]
    (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) :=
  BandGap.prediction_power hl hp hn hdiam hg hsize hc hm

end Directions
