module

public import Directions.Rigidity.BandGapQuantileGraph

/-!
# A real-valued conditional quantile on the accepted part of the auxiliary interval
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


def cutLevels (D : ℚ → α → ENNReal) (w : α × ℝ) : Set ℝ :=
  (fun q : ℚ => (q:ℝ)) '' {q | w ∈ cutGraph D q}

def horizontalValue (D : ℚ → α → ENNReal) (w : α × ℝ) :=
  sInf (cutLevels D w)

abbrev BelowRat (x : ℝ) := {r : ℚ // (r:ℝ) < x}

omit [MeasurableSpace α] in
theorem cut_levels_nonempty (hw : w ∈ cutDomain D) : (cutLevels D w).Nonempty := by
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hw
  exact ⟨_,q,hq,rfl⟩

theorem cut_levels_below (h : CutLaw η ν D L) (w : α × ℝ) : BddBelow (cutLevels D w) := by
  refine ⟨L,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  by_contra! he
  have hu := hq.2
  rw [(h.ordered w.1).2.2 q he,ENNReal.toReal_zero] at hu
  exact hq.1.not_gt hu

theorem horizontal_lt (h : CutLaw η ν D L) (hw : w ∈ cutDomain D) (x : ℝ) :
    horizontalValue D w < x ↔ ∃ q : BelowRat x, w ∈ cutGraph D q.val := by
  rw [horizontalValue,csInf_lt_iff (cut_levels_below h w) (cut_levels_nonempty hw)]
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,hx⟩
    exact ⟨⟨q,hx⟩,hq⟩
  rintro ⟨q,hq⟩
  exact ⟨_,⟨q.val,hq,rfl⟩,q.property⟩

omit [MeasurableSpace α] in
theorem horizontal_off (hw : w ∉ cutDomain D) : horizontalValue D w = 0 := by
  have hh : cutLevels D w = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨q,hq,rfl⟩
    exact hw (Set.mem_iUnion.mpr ⟨q,hq⟩)
  rw [horizontalValue,hh,Real.sInf_empty]

end BandGap

end Directions
