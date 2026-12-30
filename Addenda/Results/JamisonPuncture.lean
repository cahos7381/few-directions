module

public import Directions.Reduction.Trace27Diffuse

/-!
# Removing the origin from the list of trace hypotheses
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Slab Trace
variable {ρ : Measure (ℝ × ℝ)} {γ Λ : Measure ℝ} {s b l : ℝ}

theorem jamison_trace_origin [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ) (hl : DensityAt Λ s l)
    (ha : AwayTrace ρ s b γ) (hz : γ {0} = 0) (hp : γ ({0} : Set ℝ)ᶜ ≠ 0) :
    IsFiniteMeasure γ ∧ OrdinarySlice ρ s b γ :=
  across_origin ho hs hl ha hz hp

theorem jamison_punctured_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Measure ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] {R C M : ℝ} {S : Set (Measure ℝ)}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S l)
    (hv : ObservationBound ρ Λ) (hl : DensityAt Λ s l)
    (ha : AwayTrace ρ s b γ) (hz : γ {0} = 0) (hp : γ ({0} : Set ℝ)ᶜ ≠ 0)
    (hd : 0 < radius γ) (hm : MinAtZero γ) (he : l ≤ 3 / 2 * radius γ) :
    False :=
  punctured_contradiction hs hw ho h hr hv hl ha hz hp hd hm he

end Directions
