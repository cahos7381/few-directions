module

public import Directions.Reduction.Trace27Ramp

/-!
# From separated tests to the one-dimensional contradiction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Slab Trace
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Measure ℝ}
  {γ ρ : Measure ℝ} {k L : ℝ}

/-- No integrability hypothesis on the square of the total mass is needed. -/
theorem jamison_separated_moments [IsFiniteMeasure γ] [∀ ω, IsFiniteMeasure (Z ω)]
    [NullSingletonClass γ] (hZ : Measurable Z) (h : ContinuousMoments P Z γ)
    (ha : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω)) :
    SecondMoments P (trim Z) γ :=
  continuous_trim_moments hZ h ha

theorem jamison_large_trace [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    [∀ ω, IsFiniteMeasure (Z ω)] {Q : Ω → Prop}
    (hm : 0 < mass γ) (h : SecondMoments P Z γ) (hq : ∀ᵐ ω ∂P, Q ω) :
    ∃ ω, Q ω ∧ ∃ a : NNReal, 1 ≤ (a : ℝ) ∧ Z ω = a • γ :=
  exists_large_multiple hm h hq

/-- Only samples carrying distinct pairs are tested. -/
theorem jamison_trace_contradiction [IsProbabilityMeasure P] [∀ ω, IsFiniteMeasure (Z ω)]
    [IsProbabilityMeasure ρ] [NullSingletonClass (radial k ρ)]
    (hz : ρ {0} = 0) (hi : Integrable (fun x : ℝ => |x|⁻¹) ρ)
    (hk : 0 < k) (hm : MinAtZero (radial k ρ)) (hl : L ≤ 3 / 2 * k)
    (hZ : Measurable Z) (h : ContinuousMoments P Z (radial k ρ))
    (ht : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω) ∧ IntervalTests L (Z ω)) :
    False :=
  trace_contradiction hz hi hk hm hl hZ h ht

end Directions
