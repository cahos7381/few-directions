module

public import Directions.Reduction.Trace27Round

/-!
# From ordinary slices to the radial contradiction by deterministic selection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Slab Trace Filter
open scoped Topology
variable {ρ : Measure (ℝ × ℝ)} {μ Λ γ : Measure ℝ}
  {L R C M : ℝ} {S : Set (Measure ℝ)} {γs : ℕ → Measure ℝ} {Ls : ℕ → ℝ}

theorem jamison_trace_closure [IsFiniteMeasure γ] [NullSingletonClass γ]
    [∀ j, IsFiniteMeasure (γs j)]
    (hw : WeakLine γs γ) (hb : ∀ j, InBox (γs j) R)
    (hl : Tendsto Ls atTop (𝓝 L)) (h : ∀ j, RationalTests (Ls j) (γs j)) :
    IntervalTests L γ :=
  weak_interval_limit hw hb hl h

theorem jamison_trace_screen [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (hs : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S) : WindowScreen S :=
  screen_of_plane hs ho

theorem jamison_direct_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Measure ℝ}
    [IsFiniteMeasure γ] [NullSingletonClass γ] [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S L)
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ) :
    False :=
  plane_contradiction hs hw ho h hr hd hm hl

end Directions
