module

public import Directions.Reduction.Trace27Joined

/-!
# Boundary-null levels for an inverse-distance chord test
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

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {d T z : ℝ} {U : Set (ℝ × ℝ)}

def Gap (d : ℝ) (U : Set (ℝ × ℝ)) := ∀ x ∈ U, d ≤ len x

def gate := {z : Pair | z.2 ∈ box z.1}

def readout (U : Set (ℝ × ℝ)) :=
  ((Prod.fst ⁻¹' U) ∩ gate).indicator (fun z : Pair => (len z.1)⁻¹)

theorem gate_meas : MeasurableSet gate := by
  change MeasurableSet ({z : Pair | len z.2 < len z.1} ∩ {z | |area z.1 z.2| < len z.1})
  unfold len area
  apply MeasurableSet.inter <;> apply measurableSet_lt <;> fun_prop

theorem readout_meas (hu : MeasurableSet U) : Measurable (readout U) := by
  apply Measurable.indicator _ ((measurable_fst hu).inter gate_meas)
  unfold len
  fun_prop

theorem readout_nn (U : Set (ℝ × ℝ)) (p : Pair) : 0 ≤ readout U p :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (abs_nonneg _)) p

theorem readout_bound (hd : 0 < d) (hg : Gap d U) (p : Pair) : readout U p ≤ d⁻¹ := by
  unfold readout
  by_cases hp : p ∈ (Prod.fst ⁻¹' U) ∩ gate
  · rw [indicator_of_mem hp]
    exact (inv_le_inv₀ (hd.trans_le (hg _ hp.1)) hd).mpr (hg _ hp.1)
  · rw [indicator_of_notMem hp]
    positivity

theorem null_inter {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}
    {A B : Set α} (ha : μ (frontier A) = 0) (hb : μ (frontier B) = 0) :
    μ (frontier (A ∩ B)) = 0 :=
  measure_mono_null (frontier_inter_subset _ _) (measure_union_null
    (measure_mono_null inter_subset_left ha) (measure_mono_null inter_subset_right hb))

theorem gate_boundary [IsFiniteMeasure γ] [NullSingletonClass γ] (T : ℝ) :
    target γ T (frontier gate) = 0 := by
  let E := {z : Pair | len z.2 = len z.1} ∪ {z | |area z.1 z.2| = len z.1}
  have hm : MeasurableSet E := by
    unfold E len area
    apply MeasurableSet.union <;> apply measurableSet_eq_fun <;> fun_prop
  have h₁ : frontier {z : Pair | len z.2 < len z.1} ⊆ {z : Pair | len z.2 = len z.1} := by
    unfold len
    apply frontier_lt_subset_eq <;> fun_prop
  have h₂ : frontier {z : Pair | |area z.1 z.2| < len z.1} ⊆
      {z : Pair | |area z.1 z.2| = len z.1} := by
    unfold len area
    apply frontier_lt_subset_eq <;> fun_prop
  have hi : frontier gate ⊆ E := by
    change frontier ({z : Pair | len z.2 < len z.1} ∩ {z | |area z.1 z.2| < len z.1}) ⊆ E
    exact (frontier_inter_subset _ _).trans (union_subset_union
      (inter_subset_left.trans h₁) (inter_subset_right.trans h₂))
  apply measure_mono_null hi
  rw [target,Measure.prod_apply hm]
  calc
    _ = ∫⁻ _ : ℝ × ℝ, (0 : ENNReal) ∂γ.prod γ := by
      apply lintegral_congr_ae
      filter_upwards [product_distinct] with x hx
      exact edge_null hx T
    _ = 0 := lintegral_zero

theorem readout_level (hz : 0 < z) (U : Set (ℝ × ℝ)) :
    {p | z < readout U p} =
      ((Prod.fst ⁻¹' U) ∩ gate) ∩ (Prod.fst ⁻¹' {x | len x < z⁻¹}) := by
  ext p
  let G := (Prod.fst ⁻¹' U) ∩ gate
  change z < G.indicator (fun p => (len p.1)⁻¹) p ↔ p ∈ G ∧ len p.1 < z⁻¹
  by_cases hp : p ∈ G
  · have hl : 0 < len p.1 := (abs_nonneg _).trans_lt
      (show len p.2 < len p.1 from hp.2.1)
    rw [indicator_of_mem hp,lt_inv_comm₀ hz hl,and_iff_right hp]
  · rw [indicator_of_notMem hp]
    simp [hp,hz.not_gt]

theorem readout_boundary [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hu : (γ.prod γ) (frontier U) = 0) (T : ℝ) (hz : 0 < z) :
    target γ T (frontier {p | z < readout U p}) = 0 := by
  rw [readout_level hz]
  apply null_inter
  · exact null_inter (measure_mono_null (continuous_fst.frontier_preimage_subset _)
      (target_null_horizontal T hu)) (gate_boundary T)
  · apply measure_mono_null (continuous_fst.frontier_preimage_subset _)
    apply target_null_horizontal
    have hi : frontier {x | len x < z⁻¹} ⊆ {x | len x = z⁻¹} := by
      unfold len
      apply frontier_lt_subset_eq <;> fun_prop
    exact measure_mono_null hi (product_len_null _)

end Chord

end Trace
end Directions
