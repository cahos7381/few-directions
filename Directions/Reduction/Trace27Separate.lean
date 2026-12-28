module

public import Directions.Reduction.Trace27SliceLaw

/-!
# Uniqueness off the horizontal diagonal with one rational coordinate
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {M N : Measure (ℝ × ℝ)} {X Y : Set ℝ}

theorem covers :
    (diagonal ℝ)ᶜ =
      ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b),
        Iic (a : ℝ) ×ˢ Ioi (b : ℝ) ∪ Ioi (b : ℝ) ×ˢ Iic (a : ℝ) := by
  ext p
  simp only [mem_compl_iff, mem_diagonal_iff, mem_iUnion, mem_union, mem_prod, mem_Iic, mem_Ioi]
  constructor
  · intro h
    rcases lt_or_gt_of_ne h with h|h
    · obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
      exact ⟨a,b,by exact_mod_cast hb,Or.inl ⟨ha.le,hb'⟩⟩
    · obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
      exact ⟨a,b,by exact_mod_cast hb,Or.inr ⟨hb',ha.le⟩⟩
  · rintro ⟨a,b,hab,he⟩
    have h : (a:ℝ) < b := by exact_mod_cast hab
    rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact (hx.trans_lt (h.trans hy)).ne
    · exact (hy.trans_lt (h.trans hx)).ne'

theorem apart_tail {a b : ℝ} (h : a < b) : Apart (Iic a) (Ioi b) := by
  refine ⟨b-a,sub_pos.mpr h,fun x hx y hy => ?_⟩
  exact (sub_le_sub (le_of_lt hy) hx).trans ((le_abs_self _).trans_eq (abs_sub_comm y x))

theorem separated_ext [IsFiniteMeasure M] (hm : M (diagonal ℝ) = 0)
    (hn : N (diagonal ℝ) = 0)
    (h : ∀ X Y : Set ℝ, MeasurableSet X → Horizon Y → Apart X Y → M (X ×ˢ Y) = N (X ×ˢ Y)) :
    M = N := by
  have hlocal : ∀ X Y : Set ℝ, MeasurableSet X → Horizon Y → Apart X Y →
      M.restrict (X ×ˢ Y) = N.restrict (X ×ˢ Y) := by
    intro A B ha hb hs
    apply rect_ext
    intro U hu V hv
    rw [Measure.restrict_apply (hu.prod hv.meas),Measure.restrict_apply (hu.prod hv.meas),
      prod_inter_prod]
    exact h _ _ (hu.inter ha) (hv.inter hb) (hs.mono inter_subset_right inter_subset_right)
  have he : M.restrict (diagonal ℝ)ᶜ = N.restrict (diagonal ℝ)ᶜ := by
    rw [covers]
    apply Measure.restrict_iUnion_congr.mpr
    intro a
    apply Measure.restrict_iUnion_congr.mpr
    intro b
    by_cases hab : a < b
    case neg => simp [hab]
    simp only [hab,iUnion_true]
    have ha := apart_tail (show (a:ℝ) < b by exact_mod_cast hab)
    have hb : Horizon (Ioi (b:ℝ)) := Or.inr (Or.inr (Or.inr ⟨b,rfl⟩))
    exact Measure.restrict_union_congr.mpr
      ⟨hlocal _ _ measurableSet_Iic hb ha,hlocal _ _ measurableSet_Ioi (lower_mask a) ha.symm⟩
  rw [Measure.restrict_eq_self_of_ae_mem (s := (diagonal ℝ)ᶜ) (compl_mem_ae_iff.mpr hm),
    Measure.restrict_eq_self_of_ae_mem (s := (diagonal ℝ)ᶜ) (compl_mem_ae_iff.mpr hn)] at he
  exact he

end CutKernel

end Trace
end Directions
