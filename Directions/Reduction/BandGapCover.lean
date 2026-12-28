module

public import Directions.Reduction.BandGapGrowth

/-!
# Disjoint nearest-center cells in a finite pseudometric space
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions

namespace BandGap

variable {α : Type*} [PseudoMetricSpace α] {T W D : Finset α} {x y : α} {r s : ℝ}

def node (D : Finset α) (r : ℝ) (x : α) :=
  D.filter fun y => dist x y ≤ r

@[simp]
theorem mem_node :
    y ∈ node D r x ↔ y ∈ D ∧ dist x y ≤ r := mem_filter

def Apart (T : Finset α) (r : ℝ) :=
  (T : Set α).Pairwise fun x y => 2 * r < dist x y

theorem net (W : Finset α) (hr : 0 ≤ r) :
    ∃ T ⊆ W, Apart T r ∧ ∀ y ∈ W, ∃ x ∈ T, dist x y ≤ 2 * r := by
  let C := W.powerset.filter fun T => Apart T r
  have hc : C.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro x hx
    exact False.elim (notMem_empty _ hx)
  obtain ⟨T,hT,hm⟩ := exists_max_image C Finset.card hc
  obtain ⟨hs,ha⟩ := mem_filter.mp hT
  replace hs := mem_powerset.mp hs
  refine ⟨T,hs,ha,?_⟩
  intro y hy
  by_contra! hn
  have hyt : y ∉ T := by
    intro h
    have := hn y h
    rw [dist_self] at this
    linarith
  have hap : Apart (insert y T) r := by
    intro a ha' b hb' hab
    rcases mem_insert.mp ha' with rfl | hat
    · rcases mem_insert.mp hb' with he | hbt
      · exact False.elim (hab he.symm)
      · rw [dist_comm]
        exact hn b hbt
    · rcases mem_insert.mp hb' with he | hbt
      · rw [he]
        exact hn a hat
      · exact ha hat hbt hab
  have hi := hm (insert y T)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hs),hap⟩)
  rw [card_insert_of_notMem hyt] at hi
  exact Nat.not_succ_le_self T.card hi

def owner (T : Finset α) (y : α) :=
  if ht : T.Nonempty then (exists_min_image T (fun x => dist x y) ht).choose else y

theorem owner_min (hx : x ∈ T) (y : α) :
    owner T y ∈ T ∧ dist (owner T y) y ≤ dist x y := by
  have ht : T.Nonempty := ⟨x,hx⟩
  unfold owner
  rw [dite_eq_left ht]
  obtain ⟨ha,hb⟩ := (exists_min_image T (fun z => dist z y) ht).choose_spec
  exact ⟨ha,hb _ hx⟩

def part (D T : Finset α) (r : ℝ) (x : α) :=
  D.filter fun y => owner T y = x ∧ dist x y ≤ 2 * r

@[simp]
theorem mem_part :
    y ∈ part D T r x ↔ y ∈ D ∧ owner T y = x ∧ dist x y ≤ 2 * r := mem_filter

theorem parts_disjoint (D T : Finset α) (r : ℝ) :
    (T : Set α).PairwiseDisjoint (part D T r) := by
  intro x _ y _ hne
  apply disjoint_left.mpr
  intro z hz hz'
  exact hne ((mem_part.mp hz).2.1.symm.trans (mem_part.mp hz').2.1)

theorem node_part (ha : Apart T r) (hx : x ∈ T) :
    node D r x ⊆ part D T r x := by
  intro y hy
  obtain ⟨hD,hd⟩ := mem_node.mp hy
  obtain ⟨ht,hm⟩ := owner_min hx y
  refine mem_part.mpr ⟨hD,?_,by linarith [dist_nonneg (x := x) (y := y)]⟩
  by_contra hn
  have hsep := ha ht hx hn
  have htr := dist_triangle (owner T y) y x
  rw [dist_comm y x] at htr
  linarith

theorem part_node (D T : Finset α) (hrs : 2 * r ≤ s) (x : α) :
    part D T r x ⊆ node D s x := by
  intro y hy
  obtain ⟨hD,_,hd⟩ := mem_part.mp hy
  exact mem_node.mpr ⟨hD,hd.trans hrs⟩

theorem parts_cover (hw : W ⊆ D)
    (hc : ∀ y ∈ W, ∃ x ∈ T, dist x y ≤ 2 * r) :
    W ⊆ T.biUnion (part D T r) := by
  intro y hy
  obtain ⟨x,hx,hd⟩ := hc y hy
  obtain ⟨ht,hm⟩ := owner_min hx y
  exact mem_biUnion.mpr ⟨owner T y,ht,mem_part.mpr ⟨hw hy,rfl,hm.trans hd⟩⟩

end BandGap

end Directions
