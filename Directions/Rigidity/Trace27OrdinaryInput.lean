module

public import Directions.Rigidity.Trace27AtomicPass

/-!
# The ordinary proportional cut gives the input for central traces
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}

variable [IsFiniteMeasure σ]

theorem ordinary_screen {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ] {γ : Measure ℝ}
    [IsFiniteMeasure γ] {b L : ℝ} (hw : PlaneScreen ρ σ) (hd : DensityAt σ s L)
    (hu : OrdinarySlice ρ s b γ) : WindowScreen {γ} := by
  apply screen_of_plane (L := L) hw
  rintro ν rfl
  exact ⟨inferInstance,s,b,L,hu,hd,le_rfl⟩

theorem individual_input (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hw : PlaneScreen (centered μ o) σ) (ho : ObservationBound (centered μ o) σ)
    (hg : MeasurableSet G) (hc : OrdinaryCuts μ σ G)
    (a b c d q : ℚ) :
    ∀ᵐ z ∂parameterArea,z ∈ admissible G →
      Disjoint (Ioc (a:ℝ) b) (Ioc (c:ℝ) d) → (q:ℝ) ∈ Ioo (0:ℝ) 1 →
        OneTest (lineDensity σ z.1) q (Ioc (a:ℝ) b) (Ioc (c:ℝ) d)
          (field (centered μ o) H z) := by
  by_cases hdj : Disjoint (Ioc (a:ℝ) b) (Ioc (c:ℝ) d)
  · by_cases hq : (q:ℝ) ∈ Ioo (0:ℝ) 1
    · have hl : ∀ᵐ z ∂parameterArea, DensityAt σ z.1 (lineDensity σ z.1) :=
        Measure.quasiMeasurePreserving_fst.ae (lineDensity_ae σ)
      filter_upwards [hl,field_area hh hb,
        closed_area hh hb ho hg hc measurableSet_Ioc measurableSet_Ioc hdj hq]
        with z hd hu ht hz _ _
      exact screened_pass (ordinary_screen hw hd hu) (ordinary_box hu hb)
        ENNReal.toReal_nonneg (Ioo_subset_Icc_self hq) (ht hz)
    exact ae_of_all _ fun _ _ _ h => (hq h).elim
  exact ae_of_all _ fun _ _ h => (hdj h).elim

theorem ordinary_input (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hw : PlaneScreen (centered μ o) σ) (ho : ObservationBound (centered μ o) σ)
    (hg : MeasurableSet G) (hc : OrdinaryCuts μ σ G) :
    CutInput (centered μ o) σ G H := by
  have h a b c d := ae_all_iff.mpr (individual_input hh hb hw ho hg hc a b c d)
  have h' a b c := ae_all_iff.mpr (h a b c)
  have h'' a b := ae_all_iff.mpr (h' a b)
  have hu a := ae_all_iff.mpr (h'' a)
  filter_upwards [ae_all_iff.mpr hu] with z ht hz a b c d hdj q hq
  exact ht a b c d q hz hdj hq

end LayerBridge

end Trace
end Directions
