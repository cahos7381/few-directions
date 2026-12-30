/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRanks

/-!
# All crossing partners in a physical direction
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection.Raw

open Wiring Function

variable {P : Finset ℂ} {i j k l : ℤ} {x y : ℂ}

def Swap (P : Finset ℂ) (j i k : ℤ) := Flip (rank P j) (rank P (j+1)) i k

theorem no_step (hj : ¬valid P j) (i : ℤ) : rank P (j+1) i = rank P j i := by
  simp only [rank,column_fixed hj]

theorem swap_valid (hs : Swap P j i k) : valid P j := by
  by_contra hj
  unfold Swap Flip at hs
  rw [no_step hj,no_step hj] at hs
  omega

theorem swap_live (hp : Clean P) (hs : Swap P j i k) : live P i ∧ live P k := by
  have aux {a b : ℤ} (h : Swap P j a b) : live P a := by
    by_contra hn
    unfold Swap Flip at h
    rw [rank_ext hn,rank_ext hn] at h
    by_cases hb : live P b
    · have h₁ := rank_live hp j hb
      have h₂ := rank_live hp (j+1) hb
      unfold live at *
      omega
    rw [rank_ext hb,rank_ext hb] at h
    omega
  exact ⟨aux hs,aux hs.symm⟩

theorem swap_edge (hp : Clean P) (hs : Swap P j i k) :
    Edge P (column P j) (point P i) (point P k) := by
  obtain ⟨hi,hk⟩ := swap_live hp hs
  have hj := swap_valid hs
  have hn := hs.ne
  refine ⟨(point_spec hp hi).1,(point_spec hp hk).1,
    fun he => hn (point_injective hp hi hk he),?_⟩
  unfold Swap Flip at hs
  rw [rank_order hp hi hk,rank_order hp hk hi,rank_order hp hk hi,rank_order hp hi hk,
    column_succ hj] at hs
  unfold precedes at hs
  rw [tick_symm P (point P k) (point P i)] at hs
  rcases lt_or_gt_of_ne (hp.re_ne (point_spec hp hi).1 (point_spec hp hk).1
    (show point P i ≠ point P k from fun he => hn (point_injective hp hi hk he))) with h|h
  · simp only [h,h.not_gt,true_and,false_and,or_false,false_or] at hs
    omega
  simp only [h,h.not_gt,true_and,false_and,or_false,false_or] at hs
  omega

theorem swap_of_edge (hp : Clean P) (hj : valid P j) (hi : live P i) (hk : live P k)
    (he : Edge P (column P j) (point P i) (point P k)) : Swap P j i k := by
  unfold Swap Flip
  rw [rank_order hp hi hk,rank_order hp hk hi,rank_order hp hk hi,rank_order hp hi hk,
    column_succ hj]
  have hn := hp.re_ne he.fst he.snd he.ne
  unfold precedes
  rw [tick_symm P (point P k) (point P i),he.at_tick]
  rcases lt_or_gt_of_ne hn with h|h
  · exact Or.inl ⟨Or.inl ⟨h,le_rfl⟩,Or.inr ⟨h,Nat.lt_succ_self _⟩⟩
  exact Or.inr ⟨Or.inl ⟨h,le_rfl⟩,Or.inr ⟨h,Nat.lt_succ_self _⟩⟩

theorem swap_info (hp : Clean P) (hs : Swap P j i k) :
    valid P j ∧ live P i ∧ live P k ∧ i ≠ k ∧
      slope (point P i) (point P k) = time P j := by
  obtain ⟨hi,hk⟩ := swap_live hp hs
  exact ⟨swap_valid hs,hi,hk,hs.ne,(edge_time (swap_valid hs) (swap_edge hp hs)).symm⟩

theorem single (hp : Clean P) (hj : Swap P j i k) (hl : Swap P l i k) : j = l := by
  have he := (swap_edge hp hj).at_tick.symm.trans (swap_edge hp hl).at_tick
  rw [column_eq (swap_valid hj),column_eq (swap_valid hl)] at he
  have h₁ := (swap_valid hj).1
  have h₂ := (swap_valid hl).1
  omega

end Directions.BandGap.Lift.Rank.Projection.Raw
