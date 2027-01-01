/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGPairs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! Finite conditional entropies, in unnormalized form, along additive subgroups. -/

open Real

variable {A B : Finset ℂ} {H J W : AddSubgroup ℂ} {x y : ℂ}

def cell (A : Finset ℂ) (H : AddSubgroup ℂ) (x : ℂ) :=
  A.filter fun y => y-x∈H

def size (A : Finset ℂ) (H : AddSubgroup ℂ) (x : ℂ) : ℝ := (cell A H x).card

def entropy (A : Finset ℂ) (H : AddSubgroup ℂ) := ∑ x∈A, log (size A H x)

theorem member : y∈cell A H x ↔ y∈A ∧ y-x∈H := mem_filter

theorem cell_self (H : AddSubgroup ℂ) (hx : x∈A) : x∈cell A H x :=
  member.mpr ⟨hx,by simp⟩

theorem cell_subset (A : Finset ℂ) (H : AddSubgroup ℂ) (x : ℂ) : cell A H x ⊆ A :=
  filter_subset _ _

theorem size_one (H : AddSubgroup ℂ) (hx : x∈A) : 1 ≤ size A H x := by
  unfold size
  exact_mod_cast card_pos.mpr ⟨_,cell_self H hx⟩

theorem size_pos (H : AddSubgroup ℂ) (hx : x∈A) : 0 < size A H x :=
  zero_lt_one.trans_le (size_one H hx)

theorem size_nonneg (A : Finset ℂ) (H : AddSubgroup ℂ) (x : ℂ) : 0 ≤ size A H x := by
  unfold size
  positivity

theorem entropy_nonnegative (A : Finset ℂ) (H : AddSubgroup ℂ) : 0 ≤ entropy A H :=
  sum_nonneg fun _ hx => log_nonneg (size_one H hx)

theorem entropy_ceiling (A : Finset ℂ) (H : AddSubgroup ℂ) :
    entropy A H ≤ (A.card:ℝ) * log A.card := by
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x hx => log_le_log (size_pos H hx)
    (Nat.cast_le.mpr (card_le_card (cell_subset _ _ _)))

theorem same_cell (A : Finset ℂ) (h : y-x ∈ H) : cell A H y = cell A H x := by
  ext z
  simp only [member,and_congr_right_iff]
  intro _
  constructor
  · exact fun hz => by simpa using H.add_mem hz h
  exact fun hz => by simpa using H.sub_mem hz h

theorem split_cells (hd : ∀ t, t∈H → t∈J → t=0) (A : Finset ℂ) (x : ℂ) :
    (cell A J x : Set ℂ).PairwiseDisjoint (cell A H) := by
  intro y hy z hz hn
  apply disjoint_left.mpr
  intro t h₁ h₂
  have hh : y-z ∈ H := by simpa using H.sub_mem (member.mp h₂).2 (member.mp h₁).2
  have hj : y-z ∈ J := by simpa using J.sub_mem (member.mp hy).2 (member.mp hz).2
  exact hn (sub_eq_zero.mp (hd _ hh hj))

theorem sum_size (hd : ∀ t, t∈H → t∈J → t=0) (hH : H≤W) (hJ : J≤W)
    (A : Finset ℂ) (x : ℂ) : ∑ y∈cell A J x, size A H y ≤ size A W x := by
  unfold size
  rw [←Nat.cast_sum,←card_biUnion (split_cells hd _ _)]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
  exact member.mpr ⟨(member.mp ht).1,by simpa using W.add_mem (hH (member.mp ht).2) (hJ (member.mp hy).2)⟩

end Fibres

end ComplexGap

end Directions.Critical
