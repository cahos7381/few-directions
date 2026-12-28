module

public import Directions.Reduction.Trace27Decompose

/-!
# A singularity theorem from the ordinary cut inequalities and planar observation controls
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

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {G : Set ℝ} {R : ℝ}

theorem full_ac_domain (Λ : Measure ℝ) [IsFiniteMeasure Λ] :
    ∃ G : Set ℝ, MeasurableSet G ∧ Λ.restrict G ≪ volume ∧ (0:ℝ) ∉ G ∧ volume Gᶜ = 0 := by
  have hs := Λ.mutuallySingular_singularPart volume
  let G := hs.nullSet ∩ ({0} : Set ℝ)ᶜ
  refine ⟨G,hs.measurableSet_nullSet.inter (measurableSet_singleton _).compl,?_,
    fun h => h.2 rfl,?_⟩
  · have hz : (Λ.singularPart volume).restrict G = 0 := Measure.restrict_eq_zero.mpr
      (measure_mono_null inter_subset_left hs.measure_nullSet)
    rw [Λ.haveLebesgueDecomposition_add volume,Measure.restrict_add,hz,zero_add]
    exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)
  · rw [show G = _ from rfl,compl_inter,compl_compl]
    exact measure_union_null hs.measure_compl_nullSet (measure_singleton _)

theorem domain_null [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (h₀ : NoCenterLines ρ) (hm : MatrixMinimum ρ)
    (ha : RadialBound ρ Λ) (hg : MeasurableSet G)
    (hd : Λ.restrict G ≪ volume) (hz : (0:ℝ) ∉ G)
    (hc : CutInput ρ Λ G R) : Λ G = 0 := by
  have he := edge_law hr hp hv hg hd hz
  have ht := radial_singularity hr hp hw hv h₀ hm hg (field_meas ρ R)
    he (ordinary_field hr hp hc) ha
  exact Measure.restrict_eq_zero.mp ((Measure.MutuallySingular.self_iff _).mp
    (ht.mono_ac Measure.AbsolutelyContinuous.rfl hd))

/-- Central trace obstruction. Neither disintegrations, finite 1-energy,
a typical slope nor the absolute continuity of all directions are assumed. -/
theorem planar_singularity [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (h₀ : NoCenterLines ρ) (hm : MatrixMinimum ρ)
    (ha : RadialBound ρ Λ) (hc : CutInput ρ Λ univ R) : Λ ⟂ₘ volume := by
  obtain ⟨G,hg,hd,hz,hv'⟩ := full_ac_domain Λ
  have ht : CutInput ρ Λ G R := hc.mono fun _ h _ => h (mem_univ _)
  have he := domain_null hr hp hw hv h₀ hm ha hg hd hz ht
  exact Measure.MutuallySingular.mk he hv' (by rw [union_compl_self])

theorem planar_contradiction [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (h₀ : NoCenterLines ρ) (hm : MatrixMinimum ρ)
    (ha : RadialBound ρ Λ) (hc : CutInput ρ Λ univ R) (hn : ¬ Λ ⟂ₘ volume) : False :=
  hn (planar_singularity hr hp hw hv h₀ hm ha hc)

end CutKernel

end Trace
end Directions
