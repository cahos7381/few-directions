module

public import Directions.Reduction.Trace27RadialData

/-!
# The centered trace forces singularity of every admissible slope domain
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → Measure ℝ} {Λ : Measure ℝ}
    {G : Set ℝ} {R : ℝ}

theorem singular_if_no_positive [IsFiniteMeasure Λ] (hg : MeasurableSet G)
    (hz : ∀ᵐ s : ℝ, s ∈ G → ¬0 < lineDensity Λ s) :
    Λ.restrict G ⟂ₘ volume := by
  apply (Measure.rnDeriv_eq_zero _ _).mp
  filter_upwards [hz,Λ.rnDeriv_restrict volume hg,Λ.rnDeriv_lt_top volume] with s hs he ht
  rw [he]
  by_cases h : s ∈ G
  · rw [indicator_of_mem h]
    have hi : (Λ.rnDeriv volume s).toReal = 0 :=
      le_antisymm (not_lt.mp (hs h)) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp hi).resolve_right ht.ne
  · exact indicator_of_notMem h _

/-- On an admissible slope domain all positive absolutely continuous density
would give a forbidden central trace, even in the presence of a singular part. -/
theorem radial_singularity [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [∀ z, IsFiniteMeasure (B z)]
    (hr : 0 ≤ R) (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (h₀ : NoCenterLines ρ) (hm : MatrixMinimum ρ)
    (hg : MeasurableSet G) (hb : Measurable B) (he : EdgeLaw ρ B G)
    (ho : OrdinaryData ρ Λ B G (lineDensity Λ)) (ha : RadialBound ρ Λ) :
    Λ.restrict G ⟂ₘ volume := by
  apply singular_if_no_positive hg
  filter_upwards [lineDensity_ae Λ,labelPoint_ae Λ hg (lineDensity_measurable Λ),
    radial_ae hr hp h₀.1,radial_ratio_ae ha] with s hl hn hs hd
  intro hsg hl'
  have hk : 0 < radialRate ρ s := by linarith only [hd,hl']
  obtain ⟨ν,hν,hz,ht⟩ := hs hk
  exact atlas_contradiction hp hw hv h₀ (hm.scaled s) hg hb he ho (hn hsg) hl ht hz hk hd

end CutKernel

end Trace
end Directions
