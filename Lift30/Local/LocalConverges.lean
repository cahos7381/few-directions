module

public import Lift30.Local.LocalRankDecode

/-! # Measurability of the existence of a two-sided empirical law

Embed into a compact space, require convergence of the countable
moment coordinates and check that the decoded measure gives zero
mass to the added point. -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap Average

attribute [local instance] pointMetric pointMeasurable pointBorel

namespace Spatial

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

def coord (n : ℕ) (u : ℤ → X) : ℕ → ℝ := moments (rankLaw (OnePoint.some ∘ u) n)

theorem measurable_coord (n : ℕ) : Measurable (coord (X:=X) n) := by
  apply Measurable.of_eval
  intro j
  let g := TopologicalSpace.denseSeq C(OnePoint X,ℝ) j
  have hn : (ranks n).Nonempty := card_pos.mp (by simp)
  change Measurable (fun u : ℤ → X => ∫ x, g x ∂(sample (ranks n) hn
    (OnePoint.some ∘ u) : Measure (OnePoint X)))
  simp_rw [integral_sample]
  exact measurable_const.mul <| Finset.measurable_sum _ fun i _ =>
    g.continuous.measurable.comp (OnePoint.continuous_coe.measurable.comp
      (measurable_pi_apply i))

def compactLaw (u : ℤ → X) : ProbabilityMeasure (OnePoint X) :=
  decode (fun j => limsup (fun n => coord n u j) atTop)

theorem measurable_compactLaw :
    Measurable (fun u : ℤ → X => (compactLaw u : Measure (OnePoint X))) := by
  refine measurable_subtypeVal.comp (measurable_decode.comp (Measurable.of_eval ?_))
  intro j
  exact Measurable.limsup (f:=fun n u => coord n u j) (fun n =>
    (measurable_pi_apply j).comp (measurable_coord n))

omit [MeasurableSpace X] [BorelSpace X] in
theorem compactLaw_limit {u : ℤ → X} {v : ℕ → ℝ}
    (h : Tendsto (fun n => coord n u) atTop (𝓝 v)) :
    Tendsto (rankLaw (OnePoint.some ∘ u)) atTop (𝓝 (compactLaw u)) := by
  have hv : v ∈ Set.range (moments (K:=OnePoint X)) :=
    moments_embedding.isClosed_range.mem_of_tendsto h
      (Eventually.of_forall fun n => ⟨rankLaw (OnePoint.some ∘ u) n,rfl⟩)
  have he : (fun j => limsup (fun n => coord n u j) atTop) = v :=
    funext fun j => (tendsto_pi_nhds.mp h j).limsup_eq
  rw [moments_embedding.tendsto_nhds_iff,compactLaw,he,decode_spec hv]
  exact h

theorem compactLaw_iff (u : ℤ → X) :
    (∃ η : ProbabilityMeasure X, Tendsto (rankLaw u) atTop (𝓝 η)) ↔
      (∃ v : ℕ → ℝ, Tendsto (fun n => coord n u) atTop (𝓝 v)) ∧
      (compactLaw u : Measure (OnePoint X)) (Set.range OnePoint.some)ᶜ = 0 := by
  have hm : Measurable (OnePoint.some : X → OnePoint X) := OnePoint.continuous_coe.measurable
  have ho : MeasurableSet (Set.range (OnePoint.some : X → OnePoint X)) :=
    OnePoint.isOpenEmbedding_coe.isOpen_range.measurableSet
  constructor
  · rintro ⟨η,ht⟩
    have hk : Tendsto (rankLaw (OnePoint.some ∘ u)) atTop (𝓝 (η.map OnePoint.some)) := by
      simpa only [rank_map _ hm] using
        ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ η ht OnePoint.continuous_coe
    have hv := moments_embedding.tendsto_nhds_iff.mp hk
    refine ⟨⟨_,hv⟩,?_⟩
    rw [tendsto_nhds_unique (compactLaw_limit (u:=u) hv) hk,
      ProbabilityMeasure.toMeasure_map,Measure.map_apply hm ho.compl]
    exact measure_eq_zero_iff_ae_notMem.mpr (Eventually.of_forall fun x hx =>
      hx (Set.mem_range_self x))
  rintro ⟨⟨v,hv⟩,hn⟩
  refine ⟨(compactLaw u).map unpoint,embedding_limit OnePoint.isOpenEmbedding_coe.isEmbedding ?_⟩
  have ha : ∀ᵐ y ∂(compactLaw u : Measure (OnePoint X)), y ∈ Set.range OnePoint.some :=
    ae_iff.mpr hn
  rw [law_back hm measurable_unpoint unpoint_some ha]
  simpa only [rank_map _ hm] using compactLaw_limit hv

theorem measurable_converges :
    MeasurableSet {u : ℤ → X | ∃ η : ProbabilityMeasure X, Tendsto (rankLaw u) atTop (𝓝 η)} := by
  simp only [compactLaw_iff,Set.ofPred_and]
  refine (measurableSet_exists_tendsto (l:=atTop) (f:=coord) measurable_coord).inter ?_
  have ho : MeasurableSet (Set.range (OnePoint.some : X → OnePoint X)) :=
    OnePoint.isOpenEmbedding_coe.isOpen_range.measurableSet
  exact measurableSet_eq_fun ((Measure.measurable_coe ho.compl).comp measurable_compactLaw)
    measurable_const

end Spatial
end Directions.BandGap.Lift
