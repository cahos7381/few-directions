module

public import Directions.Rigidity.BandGapCompareFloor

/-!
# Full-scale angle tangents via signed observer comparisons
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


theorem jamison_band_linear_floor_ae (γ : Measure ℝ) [IsFiniteMeasure γ] :
    ∀ᵐ v ∂γ, LinearFloor (window γ v) :=
  linear_floor_ae γ

theorem jamison_band_between_reflections [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (he : ¬ (BetweenScales γ v).Countable) :
    ¬ (Reflections (window γ v) (share γ v)).Countable :=
  between_reflections hf he

theorem jamison_band_between_power [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (he : ¬ (BetweenScales γ v).Countable) :
    ∃ β : ℝ, 0 ≤ β ∧ SignedPower γ v β :=
  between_power hf he

/-- The two signed window comparisons suffice for all positive multipliers
at almost every angle. -/
theorem jamison_band_between_flat [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, ¬ (BetweenScales γ v).Countable) :
    ∀ᵐ v ∂γ, FlatAngle γ v :=
  between_flat_ae h

end Directions
