module

public import Directions.Rigidity.Trace27LayerPair

/-!
# The fixed-slope edge law as a Radon–Nikodym derivative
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

theorem edgeAt_rn (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H)
    (ho : ObservationBound (centered μ o) σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ∀ᵐ s,edgeAt μ o H s (S ×ˢ T) = (slopePair μ S T).rnDeriv volume s := by
  obtain ⟨G,hg,ha,hz,hf⟩ := full_ac_domain σ
  have hm : ∀ᵐ s : ℝ, s ∈ G := ae_iff.mpr hf
  have hw : (slopePair μ S T).restrict G =
      volume.withDensity (fun s => edgeAt μ o H s (S ×ˢ T)) := by
    ext U hu
    have hab : σ.restrict (U ∩ G) ≪ volume :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ inter_subset_right)).trans ha
    rw [Measure.restrict_apply hu,withDensity_apply _ hu,
      slope_pair_disintegrate hr hp ho hS hT (hu.inter hg) hab (fun h => hz h.2),
      ← Measure.restrict_restrict hu,Measure.restrict_eq_self_of_ae_mem hm]
  have hd := Measure.rnDeriv_restrict (slopePair μ S T) volume hg
  rw [hw] at hd
  filter_upwards [Measure.rnDeriv_withDensity volume (edgeAt_meas μ o H (hS.prod hT)),hd,hm]
    with s h d m
  rw [← h,d,indicator_of_mem m]

theorem edgeAt_finite (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H)
    (ho : ObservationBound (centered μ o) σ) :
    ∀ᵐ s, IsFiniteMeasure (edgeAt μ o H s) := by
  filter_upwards [edgeAt_rn hr hp ho MeasurableSet.univ MeasurableSet.univ,
    Measure.rnDeriv_lt_top (slopePair μ univ univ) volume] with s he hf
  exact ⟨by rw [univ_prod_univ] at he; exact he ▸ hf⟩

theorem edgeAt_rect (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H)
    (ho : ObservationBound (centered μ o) σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ∀ᵐ s,∀ {C 𝒜 R},AngularData μ s C 𝒜 R →
      (edgeAt μ o H s).real (S ×ˢ T) = rowPair μ C R (mark S) (mark T) := by
  filter_upwards [edgeAt_rn hr hp ho hS hT,ballRate_ae (slopePair μ S T)] with s he hb C 𝒜 R hd
  rw [Measure.real,he]
  exact tendsto_nhds_unique hb (hd.slopeDensity hS hT).limit

end LayerBridge

end Trace
end Directions
