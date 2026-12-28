module

public import Directions.Reduction.Trace27AngularRN

/-!
# Angular disintegration at almost every observation point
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

variable {ρ : Measure (ℝ × ℝ)} {η Λ : Measure ℝ} {X Y G : Set ℝ} {R : ℝ} {p : ℝ × ℝ}

theorem angular_le [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (ho : controlsAt ρ Λ p) (hg : Apart X Y) (hy : MeasurableSet Y) (hp : p.1 ∈ X) :
    angular ρ Y p ≤ Λ := by
  apply Measure.le_iff.mpr
  intro W hw
  rw [angular,Measure.map_apply (slope_meas p) hw,column,Measure.restrict_apply' (measurable_fst hy)]
  have he : slopeOf p ⁻¹' W ∩ Prod.fst ⁻¹' Y ⊆ observed p W :=
    fun q hq => ⟨separated_ne hg hp (q := q) hq.2,hq.1⟩
  exact (measure_mono he).trans ((ENNReal.toReal_le_toReal
    (measure_lt_top _ _).ne (measure_lt_top _ _).ne).mp (ho W hw))

theorem dominated_density [IsFiniteMeasure η] (hg : MeasurableSet G)
    (ha : Λ.restrict G ≪ volume) (he : η ≤ Λ) {f : ℝ → ENNReal}
    (hf : η.rnDeriv volume =ᵐ[volume] f) :
    η.restrict G = (volume.restrict G).withDensity f := by
  have hu := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono
    (subset_refl G) he)).trans ha
  have hd := (η.restrict G).haveLebesgueDecomposition_add volume
  rw [Measure.singularPart_eq_zero_of_ac hu,zero_add] at hd
  rw [hd,← withDensity_indicator hg]
  apply withDensity_congr_ae
  filter_upwards [η.rnDeriv_restrict volume hg,hf] with s hs ht
  rw [hs]
  by_cases h : s ∈ G
  · rw [indicator_of_mem h,indicator_of_mem h,ht]
  · rw [indicator_of_notMem h,indicator_of_notMem h]

theorem angular_law [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hg : Apart X Y) (hx : MeasurableSet X) (hy : Horizon Y)
    (hm : MeasurableSet G) (ha : Λ.restrict G ≪ volume) :
    ∀ᵐ p ∂column ρ X, (angular ρ Y p).restrict G =
      (volume.restrict G).withDensity (fun s : ℝ => visible ρ R Y (s,p)) := by
  filter_upwards [angular_RN hr hp ho hg hx hy,
    ae_restrict_mem (μ := ρ) (measurable_fst hx),
    ae_restrict_of_ae (s := Prod.fst ⁻¹' X) ho] with p hn ht hc
  exact dominated_density hm ha (angular_le hc hg hy.meas ht) hn

theorem angular_integral [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hg : Apart X Y) (hx : MeasurableSet X) (hy : Horizon Y)
    (hm : MeasurableSet G) (ha : Λ.restrict G ≪ volume) :
    ∀ᵐ p ∂column ρ X, ∀ f : ℝ → ENNReal, Measurable f →
      (∫⁻ q in slopeOf p ⁻¹' G, f (slopeOf p q) ∂column ρ Y) =
        ∫⁻ s in G, visible ρ R Y (s,p) * f s := by
  filter_upwards [angular_law hr hp ho hg hx hy hm ha] with p ht
  intro f hf
  have hv : Measurable (fun s : ℝ => visible ρ R Y (s,p)) :=
    (visible_meas ρ R hy.meas).comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_map hf (slope_meas p),← Measure.restrict_map (slope_meas p) hm,
    ← angular,ht,lintegral_withDensity_eq_lintegral_mul _ hv hf]
  rfl

end CutKernel

end Trace
end Directions
