module

public import Directions.Reduction.Trace27Pullback

/-!
# Normalized second moments before deleting exceptional slopes
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b h d R T : ℝ} {U : Set (ℝ × ℝ)}

theorem zoom_pair_integral [IsFiniteMeasure ρ] (hf : Measurable (f := (fun z : Pair => readout U z)))
    (hh : 0 < h) :
    (∫ z, readout U z ∂joined (zoom ρ s b T h)) =
      h⁻¹ * (h⁻¹ * ∫ p,(tube T ×ˢ tube T).indicator (fun z => readout U (split z))
        (both s b h p) ∂ρ.prod ρ) := by
  have hm : MeasurableSet (tube T) := MeasurableSet.univ.prod measurableSet_Ioc
  have hz := zoom_measurable s b h
  have he := (hf.comp measurable_split).indicator (hm.prod hm)
  rw [joined,integral_map measurable_split.aemeasurable hf.aestronglyMeasurable]
  rw [zoom,Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_nnreal_measure,
    integral_smul_nnreal_measure,NNReal.smul_def,NNReal.smul_def,Real.coe_toNNReal _ (by positivity),
    abs_of_pos hh,smul_eq_mul,smul_eq_mul,Measure.prod_restrict,Measure.map_prod_map ρ ρ hz hz]
  congr 2
  exact (integral_indicator (μ := (ρ.prod ρ).map (both s b h))
    (f := (readout U) ∘ split) (hm.prod hm)).symm.trans
      (integral_map (both_meas s b h).aemeasurable he.aestronglyMeasurable)

theorem raw_identity [IsFiniteMeasure ρ] (hp : HorizontalBound ρ R)
    (ht : 1+R ≤ T) (hh : 0 < h) (hu : MeasurableSet U) (hd : 0 < d) (hg : Gap d U) :
    (∫ z, readout U z ∂joined (zoom ρ s b T h)) =
      h⁻¹ * (h⁻¹ * ∫ p,physical s b h U p ∂ρ.prod ρ) := by
  rw [zoom_pair_integral (readout_meas hu) hh]
  congr 2
  apply integral_congr_ae
  have h₁ : ∀ᵐ p ∂ρ.prod ρ, |p.1.1| ≤ R := Measure.quasiMeasurePreserving_fst.ae hp
  have h₂ : ∀ᵐ p ∂ρ.prod ρ, |p.2.1| ≤ R := Measure.quasiMeasurePreserving_snd.ae hp
  filter_upwards [h₁,h₂] with p hx hy
  exact pull_readout hh hd hg hx hy ht

def raw (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (U : Set (ℝ × ℝ)) (h : ℝ) :=
  (∫ p,physical s b h U p ∂ρ.prod ρ) / (2*h)^2

theorem raw_limit [IsFiniteMeasure ρ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hs : OrdinarySlice ρ s b γ) (hp : HorizontalBound ρ R)
    (hu : Test γ U) :
    Tendsto (raw ρ s b U) (𝓝[>] 0) (𝓝 ((γ.prod γ).real U)) := by
  obtain ⟨d,hd,hg⟩ := hu.separate
  have ht := (test_limit hs hp (le_refl (1+R)) hu).div_const 4
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  rw [raw,raw_identity hp le_rfl hh hu.meas hd hg]
  field_simp
  ring

end Chord

end Trace
end Directions
