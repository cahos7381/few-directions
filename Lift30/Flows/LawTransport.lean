/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawProper

/-!
# Recovering a probability law on a complete separable mark space
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace Function
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T S : Ω → Ω} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {f : Ω → X} {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K]


variable {U : Axis Ω} [Nonempty X] [Nonempty K]

theorem spatial_from_embedding (hU : U.Preserves μ) (hf : Measurable f)
    {e : X → K} (he : IsEmbedding e) (hm : MeasurableEmbedding e) :
    ∃ η : Ω → ProbabilityMeasure X, SpatialLaw μ U f η := by
  let d := hm.invFun
  have hd : Measurable d := hm.measurable_invFun
  have hl : LeftInverse d e := hm.leftInverse_invFun
  let g := e ∘ f
  have hg : Measurable g := he.continuous.measurable.comp hf
  let ρ := law U.pos g
  have hu : MeasurePreserving U.pos μ μ := hU 1
  have hs : MeasurePreserving U.neg μ μ := hU (-1)
  have hr : ∀ᵐ x ∂μ, ∀ᵐ y ∂(ρ x : Measure K), y ∈ Set.range e := by
    apply law_ae hu hg
    apply (ae_map_iff hg.aemeasurable hm.measurableSet_range).mpr
    exact Eventually.of_forall fun x => ⟨f x,rfl⟩
  have hb : ∀ᵐ x ∂μ, ((ρ x).map d).map e = ρ x :=
    hr.mono fun _ hx => law_back hm.measurable hd hl hx
  refine ⟨fun x => (ρ x).map d,?_,?_,?_,?_,?_⟩
  · apply Measurable.subtype_mk
    exact (Measure.measurable_map d hd).comp
      (measurable_subtypeVal.comp (measurable_law_map hu.measurable hg))
  · intro j x
    rw [show ρ (U.move j x) = ρ x from Axis.move_fixed ρ (law_invariant U.pos g) j x]
  · filter_upwards [orbitLaw_limit hu hg,orbitLaw_reverse_limit hu hs U.inverse U.inverse' hg,hb]
      with x h₁ h₂ h₃
    constructor <;> apply embedding_limit he <;> simp only [orbit_map _ _ hm.measurable,h₃]
    · exact h₁
    exact h₂
  · filter_upwards [root_support hu hg,hb] with x hx hbx
    rw [Measure.mem_support_iff_forall]
    intro V hV
    obtain ⟨A,hAV,hA,ha⟩ := mem_nhds_iff.mp hV
    obtain ⟨G,hG,rfl⟩ := he.isInducing.isOpen_iff.mp hA
    rw [Measure.mem_support_iff_forall] at hx
    have hh := hx G (hG.mem_nhds ha)
    change 0 < (ρ x : Measure K) G at hh
    rw [← hbx,ProbabilityMeasure.toMeasure_map,Measure.map_apply hm.measurable hG.measurableSet] at hh
    exact hh.trans_le (measure_mono hAV)
  intro A hA h
  have hu' : ∀ᵐ y ∂μ.map g, d y ∈ A := by
    rw [ae_map_iff hg.aemeasurable (hd hA)]
    filter_upwards [h] with x hx
    rwa [show d (g x) = f x from hl (f x)]
  filter_upwards [law_ae hu hg hu'] with x hx
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hd.aemeasurable hA).mpr hx

omit [Nonempty K] in
theorem spatial_law [ProperSpace X] (hU : U.Preserves μ) (hf : Measurable f) :
    ∃ η : Ω → ProbabilityMeasure X, SpatialLaw μ U f η := by
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let _ := metrizableSpaceMetric (ℕ → unitInterval)
  exact spatial_from_embedding hU hf he (he.continuous.measurable.measurableEmbedding he.injective)

end Directions.BandGap.Lift.Average
