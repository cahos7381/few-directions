module

public import Directions.Rigidity.BandGapQuantileMeasurable

/-!
# All open half-line rectangles have the prescribed joint mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {α : Type} [MeasurableSpace α]
variable {η : Measure (α × ℝ)} {ν : Measure α}
variable {D : ℚ → α → ENNReal} {U : Set α} {a : α}
variable {L x y : ℝ} {r s : ℚ}

variable {w : α × ℝ}


omit [MeasurableSpace α] in
theorem rectangle_iio (U : Set α) (x : ℝ) :
    U ×ˢ Set.Iio x = ⋃ q : BelowRat x, U ×ˢ Set.Iic (q.val:ℝ) := by
  ext w
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hu,hw⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show w.2 < x from hw)
    exact ⟨⟨q,hq'⟩,hu,hq.le⟩
  rintro ⟨q,hu,hq⟩
  exact ⟨hu,(show w.2 ≤ (q.val:ℝ) from hq).trans_lt q.property⟩

theorem horizontal_rectangle [IsFiniteMeasure ν] (h : CutLaw η ν D L)
    (hu : MeasurableSet U) (x : ℝ) :
    horizontalLaw ν D (U ×ˢ Set.Iio x) = η (U ×ˢ Set.Iio x) := by
  have he : horizontalMap D ⁻¹' (U ×ˢ Set.Iio x) ∩ cutDomain D =
      ⋃ q : BelowRat x, Prod.fst ⁻¹' U ∩ cutGraph D q.val := by
    rw [← Set.inter_iUnion,← horizontal_preimage h,← Set.inter_assoc]
    rfl
  have hg : Monotone (fun q : BelowRat x => Prod.fst ⁻¹' U ∩ cutGraph D q.val) :=
    fun _ _ hrs => Set.inter_subset_inter_right _ (cut_graph_mono h hrs)
  have hh : Monotone (fun q : BelowRat x => U ×ˢ Set.Iic (q.val:ℝ)) :=
    fun _ _ hrs => Set.prod_mono_right (Set.Iic_subset_Iic.mpr (Rat.cast_le.mpr hrs))
  rw [horizontalLaw,Measure.map_apply (horizontal_map_measurable h)
    (hu.prod measurableSet_Iio),Measure.restrict_apply
    ((horizontal_map_measurable h) (hu.prod measurableSet_Iio)),he,rectangle_iio U x,
    hg.measure_iUnion,hh.measure_iUnion]
  exact iSup_congr fun q => cut_graph_mass h hu q.val

end BandGap

end Directions
