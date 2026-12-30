module

public import Lift30.Local.LocalCesaro
/-!
# A stationary extension along a continuous compact skew product

The base is Polish and may be noncompact. Compactness is obtained
from tightness of one probability and compactness of the fiber.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {B Z : Type*} [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : ProbabilityMeasure B} {m : ℕ → ProbabilityMeasure (B × Z)}

theorem fixed_marginal_subsequence (hm : ∀ n, (m n).map Prod.fst = ρ) :
    ∃ (s : ℕ → ℕ) (π : ProbabilityMeasure (B × Z)), StrictMono s ∧
      π.map Prod.fst = ρ ∧ Tendsto (m ∘ s) atTop (𝓝 π) := by
  have ht : IsTightMeasureSet {μ : Measure (B × Z) | ∃ q ∈ range m, (q : Measure (B × Z)) = μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K,hK,hs⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (ρ : Measure B))) ε hε
    refine ⟨K ×ˢ (univ : Set Z),hK.prod isCompact_univ,?_⟩
    rintro _ ⟨q,⟨n,rfl⟩,rfl⟩
    have he := hs _ (mem_singleton (ρ : Measure B))
    rw [← hm n,ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst
      hK.measurableSet.compl] at he
    have hpre : (Prod.fst : B × Z → B) ⁻¹' Kᶜ = (K ×ˢ (univ : Set Z))ᶜ := by
      ext
      simp
    rwa [hpre] at he
  obtain ⟨π,_,s,hs,he⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (x := m) (fun n => subset_closure (mem_range_self n))
  refine ⟨s,π,hs,?_,he⟩
  apply tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ π he continuous_fst)
  simp only [Function.comp_apply,hm]
  exact tendsto_const_nhds

variable {T : B → B} {U : B × Z → B × Z}

theorem average_invariant_subsequence (hU : Continuous U)
    (hm : ∀ n, (m n).map Prod.fst = ρ) (hstep : ∀ n, (m n).map U = m (n+1))
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    ∃ (s : ℕ → ℕ) (π : ProbabilityMeasure (B × Z)), StrictMono s ∧
      π.map Prod.fst = ρ ∧ π.map U = π ∧ Tendsto (lawAverage m ∘ v ∘ s) atTop (𝓝 π) := by
  have hf (n : ℕ) : (lawAverage m (v n)).map Prod.fst = ρ := by
    simp only [lawAverage_map _ _ measurable_fst,hm,lawAverage_const]
  obtain ⟨s,π,hs,hπ,he⟩ := fixed_marginal_subsequence hf
  exact ⟨s,π,hs,hπ,lawAverage_invariant hU hstep (hv.comp hs.tendsto_atTop) he,he⟩

omit [PolishSpace B] in
theorem orbit_fixed_marginal (hT : MeasurePreserving T (ρ : Measure B) (ρ : Measure B))
    (hU : Continuous U) (hproj : ∀ p, (U p).1 = T p.1)
    {π : ProbabilityMeasure (B × Z)} (hπ : π.map Prod.fst = ρ) (n : ℕ) :
    (π.map (U^[n])).map Prod.fst = ρ := by
  have he : ρ.map T = ρ := ProbabilityMeasure.toMeasure_injective hT.map_eq
  have hm : Prod.fst ∘ U = T ∘ Prod.fst := funext hproj
  induction n with
  | zero => rw [Function.iterate_zero,probability_map_id,hπ]
  | succ n ih =>
    rw [Function.iterate_succ',← probability_map_comp (π) (hU.measurable.iterate n) hU.measurable,
      probability_map_comp _ hU.measurable measurable_fst,hm,
      ← probability_map_comp _ measurable_fst hT.measurable,ih,he]

theorem compact_skew_invariant [Nonempty Z]
    (hT : MeasurePreserving T (ρ : Measure B) (ρ : Measure B))
    (hU : Continuous U) (hproj : ∀ p, (U p).1 = T p.1) :
    ∃ π : ProbabilityMeasure (B × Z), (π : Measure (B × Z)).fst = (ρ : Measure B) ∧
      MeasurePreserving U (π : Measure (B × Z)) (π : Measure (B × Z)) := by
  let p := rankGraph ρ (fun _ => Classical.arbitrary Z)
  have hp : p.map Prod.fst = ρ := rankGraph_fst ρ measurable_const
  let m (n : ℕ) := p.map (U^[n])
  have hm (n : ℕ) : (m n).map Prod.fst = ρ := orbit_fixed_marginal hT hU hproj hp n
  have hs (n : ℕ) : (m n).map U = m (n+1) := by
    unfold m
    rw [probability_map_comp _ (hU.measurable.iterate n) hU.measurable,Function.iterate_succ']
  obtain ⟨_,π,_,hf,hu,_⟩ := average_invariant_subsequence hU hm hs tendsto_id
  exact ⟨π,congrArg ProbabilityMeasure.toMeasure hf,
    hU.measurable,congrArg ProbabilityMeasure.toMeasure hu⟩

end Directions.BandGap.Lift
