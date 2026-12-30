/-
Few Directions Project. Apache-2.0.
-/
module
public import Lift30.Fields.LatticeLaw

public import Lift30.Flows.LawTransport
public import Lift30.Flows.LawFactors
public import Lift30.Ranks.RankSplit

/-!
# A diffuse coordinate and centered windows of a spatial law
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

variable {U : Axis Ω} {x : Ω} {ν : ProbabilityMeasure X} {η : Ω → ProbabilityMeasure X}


omit [MeasurableSpace Ω] [CompactSpace K] in
theorem orbit_proj {A : Ω → Ω} (h : Tendsto (orbitLaw A f x) atTop (𝓝 ν))
    {p : X → K} (hp : Continuous p) :
    Tendsto (orbitLaw A (p ∘ f) x) atTop (𝓝 (ν.map p)) := by
  simpa only [orbit_map A f hp.measurable] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hp

omit [MeasurableSpace Ω] in
theorem orbit_bounded {A : Ω → Ω} (h : Tendsto (orbitLaw A f x) atTop (𝓝 ν))
    (g : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n => birkhoffAverage ℝ A (g ∘ f) n x) atTop
      (𝓝 (∫ y, g y ∂(ν : Measure X))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [integral_orbitLaw] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g)

omit [MeasurableSpace Ω] in
theorem TwoWay.centered (h : TwoWay U f x ν) {v : ℤ → X}
    (he : ∀ i, v i = f (U.move i x)) :
    Tendsto (LatticeGap.rankLaw v) atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h₁ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.pos g)
  have h₂ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.neg g)
  apply (Rank.combine (fun i => g (v i)) (a := ∫ y, g y ∂(ν : Measure X))
    (by unfold Rank.ray; simpa only [orbitLaw,integral_sample,card_range,he,U.nat_move,Nat.cast_add,
      Nat.cast_one] using h₁)
    (by unfold Rank.ray; simpa only [orbitLaw,integral_sample,card_range,he,U.neg_move,Nat.cast_add,
      Nat.cast_one] using h₂)).congr'
  filter_upwards with n
  have hn : (LatticeGap.ranks n).Nonempty := card_pos.mp (by simp)
  change _ = ∫ y, g y ∂(sample (LatticeGap.ranks n) hn v : Measure X)
  rw [integral_sample]

theorem SpatialLaw.diffuse (h : SpatialLaw μ U f η) (hu : U.Preserves μ) (hf : Measurable f)
    {Y : Type*} [MetricSpace Y] [SeparableSpace Y] {g : X → Y} (hg : Continuous g)
    (hd : ∀ᵐ ω ∂μ, Injective fun i : ℕ => g (f (U.pos^[i] ω))) :
    ∀ᵐ ω ∂μ, ∀ y, ∀ᵐ z ∂(η ω : Measure X), g z ≠ y := by
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  let _ := metrizableSpaceMetric (ℕ → unitInterval)
  let G := e ∘ g
  have hG : Continuous G := he.continuous.comp hg
  have hT : MeasurePreserving U.pos μ μ := hu 1
  have hm := hG.measurable.comp hf
  have hd' : ∀ᵐ ω ∂μ, Injective fun i : ℕ => G (f (U.pos^[i] ω)) :=
    hd.mono fun _ hx => he.injective.comp hx
  filter_upwards [h.convergence,orbitLaw_limit hT hm,law_diffuse hT hm hd'] with ω hω he' hn y
  have heq := tendsto_nhds_unique (orbit_proj hω.pos hG) he'
  rw [← heq,ProbabilityMeasure.toMeasure_map] at hn
  have he'' := measure_singleton (μ := (η ω : Measure X).map G) (e y)
  rw [Measure.map_apply hG.measurable (measurableSet_singleton _)] at he''
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he''] with z hz hz'
  exact hz (congrArg e hz')

end Directions.BandGap.Lift.Average
