/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildPattern
public import Lift30.Flows.PathsCompact

/-!
# A compact graph of integer trajectories with a possible loss at infinity
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
namespace Paths

abbrev Record := Tail.Window → ℤ → ℤ → Bool

def hit (b : Record) (w : Tail.Window) (j k : ℤ) := b w j k = true

theorem continuous_bit (w : Tail.Window) (j k : ℤ) :
    Continuous fun b : Record => b w j k :=
  (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply w))

theorem clopen_hit (w : Tail.Window) (j k : ℤ) :
    IsClopen {b | hit b w j k} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_bit w j k)

def Consistent (b : Record) : Prop :=
  (∀ w, hit b w 0 0) ∧
  (∀ w j k l, hit b w j k → hit b w j l → k = l) ∧
  (∀ w t k j l, hit b w t k → hit b (w+(t,k)) j l → hit b w (t+j) (k+l))

def Total (b : Record) : Prop := ∀ w j, ∃ k, hit b w j k

def Valid (b : Record) : Prop := Consistent b ∧ Total b

theorem closed_consistent : IsClosed {b | Consistent b} := by
  have aux {u v r : Record → Prop}
      (hu : IsClopen {b | u b}) (hv : IsClopen {b | v b}) (hr : IsClosed {b | r b}) :
      IsClosed {b | u b → v b → r b} := by
    have he : {b | u b → v b → r b} = {b | u b}ᶜ ∪ {b | v b}ᶜ ∪ {b | r b} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [he]
    exact (hu.2.isClosed_compl.union hv.2.isClosed_compl).union hr
  simp only [Consistent,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_iInter fun w => (clopen_hit w 0 0).1).inter (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun w => isClosed_iInter fun j =>
      isClosed_iInter fun k => isClosed_iInter fun l =>
        aux (clopen_hit w j k) (clopen_hit w j l) ?_
    by_cases h : k = l <;> simp [h]
  exact isClosed_iInter fun w => isClosed_iInter fun t => isClosed_iInter fun k =>
    isClosed_iInter fun j => isClosed_iInter fun l =>
      aux (clopen_hit w t k) (clopen_hit (w+(t,k)) j l) (clopen_hit w (t+j) (k+l)).1

theorem measurable_valid : MeasurableSet {b | Valid b} := by
  rw [show {b | Valid b} = {b | Consistent b} ∩ {b | Total b} from rfl]
  refine closed_consistent.measurableSet.inter ?_
  simp only [Total,Set.ofPred_forall,Set.ofPred_exists]
  exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun j =>
    MeasurableSet.iUnion fun k => (clopen_hit w j k).1.measurableSet

def disp (b : Record) (w : Tail.Window) (j : ℤ) : ℤ :=
  if h : Valid b then (h.2 w j).choose else 0

theorem spec {b : Record} (h : Valid b) (w : Tail.Window) (j : ℤ) :
    hit b w j (disp b w j) := by
  rw [disp,dite_eq_left h]
  exact (h.2 w j).choose_spec

theorem disp_iff {b : Record} (h : Valid b) (w : Tail.Window) (j k : ℤ) :
    disp b w j = k ↔ hit b w j k := by
  constructor
  · rintro rfl
    exact spec h _ _
  exact h.1.2.1 w j _ k (spec h _ _)

@[simp] theorem disp_zero (b : Record) (w : Tail.Window) : disp b w 0 = 0 := by
  by_cases h : Valid b
  · exact (disp_iff h _ _ _).mpr (h.1.1 _)
  exact dite_eq_right h

theorem compose (b : Record) (w : Tail.Window) (t j : ℤ) :
    disp b w (t+j) = disp b w t + disp b (w + (t, disp b w t)) j := by
  by_cases h : Valid b
  · exact (disp_iff h _ _ _).mpr (h.1.2.2 _ _ _ _ _ (spec h _ _) (spec h _ _))
  simp only [disp,dite_eq_right h,add_zero]

theorem measurable_disp (w : Tail.Window) (j : ℤ) : Measurable fun b => disp b w j := by
  intro A _
  have he : (fun b => disp b w j) ⁻¹' A =
      ({b | Valid b} ∩ ⋃ k : A, {b | hit b w j k.val}) ∪
        ({b | Valid b}ᶜ ∩ {b : Record | (0:ℤ) ∈ A}) := by
    ext b
    by_cases h : Valid b
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq,h,true_and,not_true_eq_false,false_and,or_false,
        ← disp_iff h]
      exact ⟨fun hk => ⟨⟨_,hk⟩,rfl⟩,fun ⟨k,hk⟩ => hk.symm ▸ k.property⟩
    simp [h,disp]
  rw [he]
  have hz : MeasurableSet {b : Record | (0:ℤ) ∈ A} := by
    by_cases h : (0:ℤ) ∈ A <;> simp [h]
  exact (measurable_valid.inter (MeasurableSet.iUnion fun k : A =>
    (clopen_hit w j k.val).1.measurableSet)).union
      (measurable_valid.compl.inter hz)

end Paths

end Directions.BandGap.Lift.Rank.Wild
