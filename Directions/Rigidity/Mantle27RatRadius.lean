module

public import Directions.Reduction.Mantle27Edges

/-!
# Measurability of full angular differentiation via rational radii
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Metric

/-- Closed balls can have mass at their boundaries. Strict one-sided
interpolation avoids continuity assumptions on their masses. -/
theorem boxMean_rat_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {s L : ℝ} :
    Tendsto (fun r : ℚ => boxMean μ s r)
      (comap Rat.cast (𝓝[>] (0:ℝ))) (𝓝 L) ↔ BoxData μ s L := by
  refine ⟨fun h => BoxData.of_limit ?_,fun h => h.limit.comp tendsto_comap⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hb,hL⟩ := exists_between ha
    obtain ⟨δ,hδ,hd⟩ := ((nhdsGT_basis (0:ℝ)).comap (Rat.cast : ℚ → ℝ)).eventually_iff.mp
      ((tendsto_order.mp h).1 b hL)
    refine (nhdsGT_basis 0).eventually_iff.mpr ⟨δ,hδ,fun r hr => hb.trans_le ?_⟩
    obtain ⟨u,_,hu,ht⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_mono r
    rw [boxMean,le_div_iff₀ (mul_pos (by norm_num) hr.1)]
    apply le_of_tendsto ((ht.const_mul 2).const_mul b)
    filter_upwards [ht.eventually (lt_mem_nhds hr.1)] with i hi
    change 0 < (u i:ℝ) at hi
    have hu₀ : (u i : ℝ) < r := hu i
    have he := hd (x := u i) ⟨hi,hu₀.trans hr.2⟩
    rw [boxMean,lt_div_iff₀ (mul_pos (by norm_num) hi)] at he
    exact he.le.trans (measureReal_mono (closedBall_subset_closedBall hu₀.le))
  intro a ha
  obtain ⟨b,hL,hb⟩ := exists_between ha
  obtain ⟨δ,hδ,hd⟩ := ((nhdsGT_basis (0:ℝ)).comap (Rat.cast : ℚ → ℝ)).eventually_iff.mp
    ((tendsto_order.mp h).2 b hL)
  refine (nhdsGT_basis 0).eventually_iff.mpr ⟨δ,hδ,fun r hr => lt_of_le_of_lt ?_ hb⟩
  obtain ⟨u,_,hu,ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono r
  rw [boxMean,div_le_iff₀ (mul_pos (by norm_num) hr.1)]
  apply ge_of_tendsto ((ht.const_mul 2).const_mul b)
  filter_upwards [ht.eventually (gt_mem_nhds hr.2)] with i hi
  have hu₀ : r < (u i : ℝ) := hu i
  have he := hd (x := u i) ⟨hr.1.trans hu₀,hi⟩
  rw [boxMean,div_lt_iff₀ (mul_pos (by norm_num) (hr.1.trans hu₀))] at he
  exact le_trans (measureReal_mono (closedBall_subset_closedBall hu₀.le)) he.le

theorem measurableSet_boxData {X : Type*} [MeasurableSpace X]
    (v : X → Measure ℝ) [∀ p, IsFiniteMeasure (v p)]
    (f : X → ℝ) (h : ∀ r : ℚ, Measurable (fun x => boxMean (v x) (f x) r)) :
    MeasurableSet {x | ∃ L, BoxData (v x) (f x) L} := by
  simp_rw [← boxMean_rat_iff]
  exact measurableSet_exists_tendsto h

end Directions.Mantle
