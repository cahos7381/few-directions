module

public import Directions.Rigidity.BandGapBalanceSigned

/-!
# From sign-reversing scales to flat tangents
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}


/-- At each center, uncountably many sign-reversing scales force a symmetric
power law for both sides at every multiplier. -/
theorem jamison_band_reflection_power [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hp : WindowPositive γ v) (hr : ¬ (Reflections (window γ v) (share γ v)).Countable) :
    ∃ β : ℝ, 0 ≤ β ∧ SignedPower γ v β :=
  signed_power_of_reflections hp hr

/-- For any measure, the centers with a non-unit signed exponent are countable. -/
theorem jamison_band_exceptional_angles (γ : Measure ℝ) :
    {v | ∃ β, SignedPower γ v β ∧ β ≠ 1}.Countable :=
  exceptional_power_countable γ

theorem jamison_band_signed_flat [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, ∃ β, SignedPower γ v β) : ∀ᵐ v ∂γ, FlatAngle γ v :=
  flat_of_signed_power h

theorem jamison_band_reflections_flat [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, WindowPositive γ v ∧
      ¬ (Reflections (window γ v) (share γ v)).Countable) : ∀ᵐ v ∂γ, FlatAngle γ v :=
  flat_of_reflections h

end Directions
