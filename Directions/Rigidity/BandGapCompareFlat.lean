module

public import Directions.Rigidity.BandGapCompareReflect

/-!
# Signed observer comparisons imply full-scale flat angle tangents
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

variable {l h d e : ℝ} {A B : Bool → ℝ → ℝ}


theorem between_reflections [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (he : ¬ (BetweenScales γ v).Countable) :
    ¬ (Reflections (window γ v) (share γ v)).Countable := by
  have hm := regular_of_between hf he
  intro hc
  apply he
  refine ((ratio_continuous_off_countable hm).union (hc.image Real.exp)).mono ?_
  intro s hs
  by_cases hs' : RatioContinuous (window γ v) s
  · exact Or.inr ⟨_,stable_reflection hf hm hs hs',Real.exp_log hs.1⟩
  exact Or.inl hs'

theorem between_power [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (he : ¬ (BetweenScales γ v).Countable) :
    ∃ β : ℝ, 0 ≤ β ∧ SignedPower γ v β :=
  signed_power_of_reflections (floor_positive hf) (between_reflections hf he)

theorem between_flat [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, LinearFloor (window γ v) ∧ ¬ (BetweenScales γ v).Countable) :
    ∀ᵐ v ∂γ, FlatAngle γ v := by
  apply flat_of_reflections
  filter_upwards [h] with v hv
  exact ⟨floor_positive hv.1,between_reflections hv.1 hv.2⟩

end BandGap

end Directions
