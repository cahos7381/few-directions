/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildFlips

/-!
# Total variation of a wire over physical columns
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection.Raw

open Wiring Function

variable {P : Finset ℂ} {i j k l : ℤ} {x y : ℂ}

def meets (P : Finset ℂ) (i j : ℤ) : Finset ℂ :=
  P.filter fun y => valid P j ∧ tick P (point P i) y = column P j

theorem cost_step (hp : Clean P) (hi : live P i) (j : ℤ) :
    |rank P (j+1) i - rank P j i| ≤ ((meets P i j).card : ℤ) := by
  by_cases hj : valid P j
  · let x := point P i
    let A := Wiring.lower P (column P j) x
    let B := Wiring.lower P (column P (j+1)) x
    let C := meets P i j
    have h (y : ℂ) (hy : y ∈ P) (hc : y ∉ C) : y ∈ B ↔ y ∈ A := by
      have ht : tick P y x ≠ column P j := by
        rw [tick_symm]
        exact fun he => hc (mem_filter.mpr ⟨hy,hj,he⟩)
      unfold B A Wiring.lower
      rw [mem_filter, mem_filter, and_iff_right hy, and_iff_right hy, column_succ hj]
      unfold precedes
      rw [show column P j+1 ≤ tick P y x ↔ column P j ≤ tick P y x by omega,
        show tick P y x < column P j+1 ↔ tick P y x < column P j by omega]
    have hb : B ⊆ A ∪ C := by
      intro y hy
      by_cases hc : y ∈ C
      · exact mem_union_right _ hc
      exact mem_union_left _ ((h y (mem_filter.mp hy).1 hc).mp hy)
    have ha : A ⊆ B ∪ C := by
      intro y hy
      by_cases hc : y ∈ C
      · exact mem_union_right _ hc
      exact mem_union_left _ ((h y (mem_filter.mp hy).1 hc).mpr hy)
    have h₁ := (card_le_card ha).trans (card_union_le _ _)
    have h₂ := (card_le_card hb).trans (card_union_le _ _)
    rw [rank_value hp hi,rank_value hp hi,abs_le]
    change -(C.card:ℤ) ≤ (B.card:ℤ) - A.card ∧ (B.card:ℤ) - A.card ≤ C.card
    omega
  simp [no_step hj]

theorem meets_sum (P : Finset ℂ) (i r : ℤ) (J : Finset ℤ) :
    ∑ j ∈ J, ((meets P i (j + r)).card:ℤ) ≤ (P.card:ℤ) := by
  have he : ∑ j ∈ J, (meets P i (j+r)).card =
      (J.biUnion fun j => meets P i (j+r)).card := by
    symm
    apply card_biUnion
    intro a _ b _ hn
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨_,ha,h₁⟩ := mem_filter.mp hy
    obtain ⟨_,hb,h₂⟩ := mem_filter.mp hz
    rw [column_eq ha] at h₁
    rw [column_eq hb] at h₂
    have h₃ := ha.1
    have h₄ := hb.1
    omega
  rw [← Nat.cast_sum,he]
  exact Nat.cast_le.mpr (card_le_card (by
    intro y hy
    obtain ⟨_,_,hb⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hb).1))

theorem variation (hp : Clean P) (hi : live P i) (J : Finset ℤ) (r : ℤ) (s : ℕ) :
    ∑ j ∈ J, |rank P (j+r+s) i-rank P (j+r) i| ≤ s*(P.card:ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [Nat.cast_succ,← add_assoc, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih (meets_sum P i (r+s) J))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h := cost_step hp hi (j+r+s)
    rw [← add_assoc j r]
    exact (abs_sub_le _ (rank P (j+r+s) i) _).trans
      (by rw [add_comm]; exact add_le_add le_rfl h)

theorem travel (hp : Clean P) (hi : live P i) (J : Finset ℤ) (k : ℤ) :
    ∑ j ∈ J, |rank P (j+k) i-rank P j i| ≤ |k| *(P.card:ℤ) := by
  rcases le_total 0 k with hk|hk
  · simpa only [Int.toNat_of_nonneg hk,add_zero,abs_of_nonneg hk] using
      variation hp hi J 0 k.toNat
  have h := variation hp hi J k (-k).toNat
  simp only [Int.toNat_of_nonneg (neg_nonneg.mpr hk),add_neg_cancel_right] at h
  rw [abs_of_nonpos hk]
  simpa only [abs_sub_comm (rank P _ i) (rank P (_+k) i)] using h

end Directions.BandGap.Lift.Rank.Projection.Raw
