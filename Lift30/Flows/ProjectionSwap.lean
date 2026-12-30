/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionRank

/-!
# Matching adjacent exchanges at the retained directions
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring

variable {P : Finset ℂ} {i j k l : ℤ} {x y : ℂ}

def Swap (P : Finset ℂ) (j i k : ℤ) := Flip (rank P j) (rank P (j+1)) i k

theorem idle {a : ℕ} (hx : x ∈ P) (ha : ¬fires P a x) :
    spot P (a+1) x = spot P a x := by
  suffices prev P (a+1) x = prev P a x by rw [spot,spot,this]
  ext y
  rw [prev_iff,prev_iff]
  apply and_congr_right
  intro hy
  by_cases h : y = x
  · simp [h,beforeAt_irrefl]
  have hh : moment P y x ≠ a := fun ht => ha ⟨y,Event.flip ⟨hy,hx,h,ht⟩⟩
  unfold beforeAt
  rw [show a+1 ≤ moment P y x ↔ a ≤ moment P y x by omega,
    show moment P y x < a+1 ↔ moment P y x < a by omega]

theorem place_step (hp : Clean P) (a : ℕ) (hx : x ∈ P) :
    |spot P (a+1) x-spot P a x| ≤ 1 := by
  by_cases hh : fires P a x
  · obtain ⟨y,hy⟩ := hh
    have hs := (hp.swap hy).1
    unfold jump at hs
    rw [abs_le]
    omega
  rw [idle hx hh,sub_self,abs_zero]
  omega

theorem no_step (hj : ¬valid P j) (i : ℤ) : rank P (j+1) i = rank P j i := by
  simp only [rank,column_fixed hj]

theorem movement (hp : Clean P) (j i : ℤ) : |rank P (j+1) i-rank P j i| ≤ 1 := by
  by_cases hj : valid P j
  · by_cases hi : live P i
    · rw [rank_eq hi,rank_eq hi,column_succ hj]
      exact place_step hp _ (point_spec hp hi).1
    rw [rank_ext hi,rank_ext hi,sub_self,abs_zero]
    omega
  rw [no_step hj,sub_self,abs_zero]
  omega

theorem swap_valid (hs : Swap P j i k) : valid P j := by
  by_contra hj
  unfold Swap Flip at hs
  rw [no_step hj,no_step hj] at hs
  omega

theorem swap_live (hp : Clean P) (hs : Swap P j i k) : live P i ∧ live P k := by
  have hi := abs_le.mp (movement hp j i)
  have hk := abs_le.mp (movement hp j k)
  unfold Swap Flip at hs
  constructor
  · by_contra hn
    rw [rank_ext hn,rank_ext hn] at hs
    omega
  by_contra hn
  rw [rank_ext hn,rank_ext hn] at hs
  omega

theorem swap_edge (hp : Clean P) (hs : Swap P j i k) :
    Event P (column P j) (point P i) (point P k) := by
  obtain ⟨hi,hk⟩ := swap_live hp hs
  have hj := swap_valid hs
  have hn := hs.ne
  refine ⟨(point_spec hp hi).1,(point_spec hp hk).1,
    fun he => hn (point_injective hp hi hk he),?_⟩
  unfold Swap Flip at hs
  rw [rank_order hp hi hk,rank_order hp hk hi,rank_order hp hk hi,rank_order hp hi hk,
    column_succ hj] at hs
  unfold beforeAt at hs
  rw [moment_symm P (point P k) (point P i)] at hs
  rcases lt_or_gt_of_ne (hp.re_ne (point_spec hp hi).1 (point_spec hp hk).1
    (show point P i ≠ point P k from fun he => hn (point_injective hp hi hk he))) with h|h
  · simp only [h,h.not_gt,true_and,false_and,or_false,false_or] at hs
    omega
  simp only [h,h.not_gt,true_and,false_and,or_false,false_or] at hs
  omega

theorem swap_of_edge (hp : Clean P) (hj : valid P j) (hi : live P i) (hk : live P k)
    (he : Event P (column P j) (point P i) (point P k)) : Swap P j i k := by
  have h₁ := (hp.swap he).2.2.2
  have h₂ := (hp.swap he.flip).2.2.2
  have hn := (hp.place_inj (column P j)).ne he.fst he.snd he.ne
  unfold Swap Flip
  rw [rank_eq hi,rank_eq hi,rank_eq hk,rank_eq hk,column_succ hj,h₁,h₂]
  omega

theorem swap_info (hp : Clean P) (hs : Swap P j i k) :
    valid P j ∧ live P i ∧ live P k ∧ i ≠ k ∧
      slope (point P i) (point P k) = time P j := by
  obtain ⟨hi,hk⟩ := swap_live hp hs
  exact ⟨swap_valid hs,hi,hk,hs.ne,(edge_time (swap_valid hs) (swap_edge hp hs)).symm⟩

theorem single (hp : Clean P) (hj : Swap P j i k) (hl : Swap P l i k) : j = l := by
  have he := (swap_edge hp hj).index (swap_edge hp hl)
  rw [column_eq (swap_valid hj),column_eq (swap_valid hl)] at he
  have h₁ := (swap_valid hj).1
  have h₂ := (swap_valid hl).1
  omega

end Directions.BandGap.Lift.Rank.Projection

