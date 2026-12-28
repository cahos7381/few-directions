module

public import Directions.Reduction.Trace27Separate

/-!
# The ordinary edge disintegration on any absolutely continuous angular domain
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

theorem physical_diagonal (ρ : Measure (ℝ × ℝ)) (hz : (0:ℝ) ∉ G)
    (W : Set (ℝ × ℝ)) : readSnd (physicalLaw ρ G) W (diagonal ℝ) = 0 := by
  rw [readSnd_apply _ _ measurableSet_diagonal]
  apply measure_mono_null (prod_mono (subset_univ W) (subset_refl _))
  have hm : MeasurableSet ((univ : Set (ℝ × ℝ)) ×ˢ diagonal ℝ) :=
    MeasurableSet.univ.prod measurableSet_diagonal
  rw [physicalLaw,Measure.map_apply coordinates_meas hm,
    Measure.restrict_apply (coordinates_meas hm)]
  apply measure_mono_null _ (measure_empty (μ := ρ.prod ρ))
  intro p hp
  have he : p.1.1 = p.2.1 := hp.1.2
  have ht : direction p = 0 := by rw [direction,slopeOf,he,sub_self,div_zero]
  have hg : direction p ∈ G := hp.2
  exact hz (ht ▸ hg)

theorem slice_diagonal (ρ : Measure (ℝ × ℝ)) (R : ℝ) (G : Set ℝ)
    (W : Set (ℝ × ℝ)) : readSnd (sliceLaw ρ R G) W (diagonal ℝ) = 0 := by
  rw [readSnd_apply _ _ measurableSet_diagonal]
  apply measure_mono_null (prod_mono (subset_univ W) (subset_refl _))
  have hm : MeasurableSet ((univ : Set (ℝ × ℝ)) ×ˢ diagonal ℝ) :=
    MeasurableSet.univ.prod measurableSet_diagonal
  rw [sliceLaw,withDensity_apply _ hm]
  apply (lintegral_eq_zero_iff jacobian_meas).mpr
  filter_upwards [ae_restrict_mem hm] with w hw
  have he : w.2.1 = w.2.2 := hw.2
  simp only [jacobian,len,he,sub_self,abs_zero,ENNReal.ofReal_zero,Pi.zero_apply]

theorem measure_decomposition [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hm : MeasurableSet G) (ha : Λ.restrict G ≪ volume) (hz : (0:ℝ) ∉ G) :
    physicalLaw ρ G = sliceLaw ρ R G := by
  apply Measure.ext_prod
  intro W V hw hv
  have he : readSnd (physicalLaw ρ G) W = readSnd (sliceLaw ρ R G) W := by
    apply separated_ext (physical_diagonal ρ hz W) (slice_diagonal ρ R G W)
    intro X Y hx hy hg
    rw [readSnd_apply _ _ (hx.prod hy.meas),readSnd_apply _ _ (hx.prod hy.meas)]
    exact separated_rect hr hp ho hg hx hy hm ha hw
  rw [← readSnd_apply _ _ hv,← readSnd_apply _ _ hv,he]

theorem edge_law [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hm : MeasurableSet G) (ha : Λ.restrict G ≪ volume) (hz : (0:ℝ) ∉ G) :
    EdgeLaw ρ (field ρ R) G := by
  intro Φ hf
  have he := slice_integral (ρ := ρ) R G hf
  rw [← measure_decomposition hr hp ho hm ha hz,physicalLaw,
    lintegral_map hf coordinates_meas] at he
  exact he

end CutKernel

end Trace
end Directions
