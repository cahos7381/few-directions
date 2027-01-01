/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudMeasure

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average


namespace Empirical
open scoped ENNReal

open Set TopologicalSpace
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [ProperSpace X] [SeparableSpace X] {ν : ℕ → ProbabilityMeasure X}

def Confined (ν : ℕ → ProbabilityMeasure X) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
    ∀ᶠ n : ℕ in atTop, (ν n:Measure X).real Kᶜ ≤ ε

theorem Confined.compact (h : Confined ν) :
    IsCompact (closure (Set.range ν)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => he.symm ▸ le_top⟩
  obtain ⟨K,hK,h₀⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₀
  have hs (i : Fin N) : ∃ V : Set X, IsCompact V ∧ (ν i:Measure X) Vᶜ ≤ ε := by
    obtain ⟨V,hV,hv⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ:=(ν i:Measure X))) ε hε
    exact ⟨V,hV,hv _ (Set.mem_singleton _)⟩
  choose V hv hv' using hs
  refine ⟨K ∪ ⋃ i, V i,hK.union (isCompact_iUnion hv),?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  rcases le_or_gt N n with hn | hn
  · apply (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
    rw [←ENNReal.ofReal_toReal he]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ENNReal.toReal_nonneg).mpr
      (hN n hn)
  exact (measure_mono (Set.compl_subset_compl.mpr
    ((Set.subset_iUnion V ⟨n,hn⟩).trans Set.subset_union_right))).trans (hv' ⟨n,hn⟩)

theorem Confined.extract (h : Confined ν) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨μ,_,φ,hφ,hν⟩ := h.compact.tendsto_subseq (x:=ν)
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨φ,μ,hφ,hν⟩

end Empirical
end Directions.BandGap.Lift.Rank.Wild
