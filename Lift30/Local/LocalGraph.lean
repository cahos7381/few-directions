module

public import Lift30.Local.LocalDensity
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak compactness of graph laws with a fixed rank marginal

The mark takes values in a compact metric space, even when actual
coordinates escape. No independence or moment hypothesis is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

def rankGraph (ρ : ProbabilityMeasure X) (f : X → Z) : ProbabilityMeasure (X × Z) :=
  ρ.map (fun x => (x,f x))

theorem rankGraph_fst (ρ : ProbabilityMeasure X) {f : X → Z} (hf : Measurable f) :
    (rankGraph ρ f).map Prod.fst = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hm : Measurable (fun x => (x,f x)) := measurable_id.prodMk hf
  rw [rankGraph,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst hm]
  exact Measure.map_id

variable [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [CompleteSpace X]
    [MetricSpace Z] [CompactSpace Z] [BorelSpace Z] {f : ℕ → X → Z}

omit [BorelSpace Z] in
theorem rankGraph_tight (ρ : ProbabilityMeasure X) (hf : ∀ n, Measurable (f n)) :
    IsTightMeasureSet {μ : Measure (X × Z) |
      ∃ q ∈ range (fun n => rankGraph ρ (f n)), (q : Measure (X × Z)) = μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,hs⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := (ρ : Measure X))) ε hε
  refine ⟨K ×ˢ (univ : Set Z),hK.prod isCompact_univ,?_⟩
  rintro _ ⟨q,⟨n,rfl⟩,rfl⟩
  have hm : Measurable (fun x => (x,f n x)) := measurable_id.prodMk (hf n)
  dsimp only
  rw [rankGraph,ProbabilityMeasure.toMeasure_map,Measure.map_apply hm
    (hK.measurableSet.prod MeasurableSet.univ).compl]
  have he : (fun x => (x,f n x)) ⁻¹' (K ×ˢ (univ : Set Z))ᶜ = Kᶜ := by
    ext
    simp
  rw [he]
  exact hs _ (mem_singleton _)

theorem rankGraph_subsequence (ρ : ProbabilityMeasure X) (hf : ∀ n, Measurable (f n)) :
    ∃ (s : ℕ → ℕ) (π : ProbabilityMeasure (X × Z)), StrictMono s ∧
      (π : Measure (X × Z)).fst = (ρ : Measure X) ∧
      Tendsto (fun n => rankGraph ρ (f (s n))) atTop (𝓝 π) := by
  have hk := isCompact_closure_of_isTightMeasureSet (rankGraph_tight ρ hf)
  obtain ⟨π,_,s,hs,he⟩ := hk.tendsto_subseq (x := fun n => rankGraph ρ (f n))
    (fun n => subset_closure (mem_range_self n))
  refine ⟨s,π,hs,?_,he⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π he continuous_fst
  have hρ : π.map Prod.fst = ρ := by
    apply tendsto_nhds_unique hm
    simp only [Function.comp_apply,rankGraph_fst ρ (hf _)]
    exact tendsto_const_nhds
  rw [Measure.fst,← ProbabilityMeasure.toMeasure_map,hρ]

end Directions.BandGap.Lift
