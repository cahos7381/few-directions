module

public import Directions.Reduction.Trace27Atlas

/-!
# The final trace contradiction from an ordinary disintegration
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Trace Slab Trace.Chord

theorem jamison_trace_atlas {ρ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → Measure ℝ} {Λ ν : Measure ℝ}
    {L : ℝ → ℝ} {G : Set ℝ} {s l k R : ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    [∀ z, IsFiniteMeasure (B z)]
    (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ) (hv : ObservationBound ρ Λ)
    (h₀ : NoCenterLines ρ) (hm : MatrixMinimum ρ)
    (hg : MeasurableSet G) (hb : Measurable B) (he : EdgeLaw ρ B G)
    (ho : OrdinaryData ρ Λ B G L) (hn : LabelPoint Λ G L s l)
    (hl : DensityAt Λ s l) (ht : RayData ρ s k ν) (hz : ν {0} = 0)
    (hk : 0 < k) (hd : l ≤ 3 / 2 * k) : False :=
  atlas_contradiction hp hw hv h₀ (hm.scaled s) hg hb he ho hn hl ht hz hk hd

end Directions
