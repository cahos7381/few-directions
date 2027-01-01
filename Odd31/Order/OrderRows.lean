/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderNine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

namespace Rows

variable {r s m n i j : ℕ}

theorem row_center (r m n : ℕ) : Balanced (rowModel r m n) 0 :=
  FamilyKey.symmetric_model _ _

theorem dimensions (hr : 2≤r) (hb : 3≤r ∨ 2≤m+n) (hs : 2≤s) (hc : 3≤s ∨ 2≤ i+j)
    (ho : SameOrder (rowModel r m n) (rowModel s i j)) :
    r=s ∧ m+n=i+j ∧ ((m=i ∧ n=j) ∨ 4≤r ∨ 2≤m+n) := by
  obtain ⟨f,hf⟩ := centered (row_critical hr m n) (row_center ..) (row_center ..) ho
  by_cases hu : 4≤r ∨ 2≤m+n
  · obtain ⟨ha,he⟩ := dimension hf hr (same_height hf hr hu)
    exact ⟨ha,he,Or.inr hu⟩
  by_cases hv : 4≤s ∨ 2≤ i+j
  · obtain ⟨g,hg⟩ := centered (row_critical hs i j) (row_center ..) (row_center ..) ho.symm
    obtain ⟨ha,he⟩ := dimension hg hs (same_height hg hs hv)
    omega
  have ht := hf.orient.card
  rw [rows_card,rows_card] at ht
  obtain rfl : r=3 := by omega
  obtain rfl : s=3 := by omega
  refine ⟨rfl,by omega,Or.inl ?_⟩
  by_contra hn
  have hm : (m=1 ∧ n=0 ∧ i=0 ∧ j=1) ∨ (m=0 ∧ n=1 ∧ i=1 ∧ j=0) := by omega
  rcases hm with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact nine_distinct ho
  exact nine_distinct ho.symm

theorem head_le (hr : 2≤r) (hk : 4≤r ∨ 2≤m+n)
    (ho : SameOrder (rowModel r m n) (rowModel r i j)) :
    head r (halves m n) ⊆ head r (halves i j) := by
  obtain ⟨f,hf⟩ := centered (row_critical hr m n) (row_center ..) (row_center ..) ho
  exact Frame.head_subset ⟨hf,hr,same_height hf hr hk⟩

theorem order_iff (hr : 2≤r) (hb : 3≤r ∨ 2≤m+n) (hs : 2≤s) (hc : 3≤s ∨ 2≤ i+j) :
    SameOrder (rowModel r m n) (rowModel s i j) ↔
      r=s ∧ m+n=i+j ∧ min m ((r-1)/2) = min i ((s-1)/2) ∧ min n (r/2) = min j (s/2) := by
  constructor
  · intro ho
    obtain ⟨rfl,he,hf⟩ := dimensions hr hb hs hc ho
    refine ⟨rfl,he,?_⟩
    rcases hf with ⟨rfl,rfl⟩|hf
    · exact ⟨rfl,rfl⟩
    exact (head_iff hr).mp (le_antisymm (head_le hr hf ho)
      (head_le hr (by omega) ho.symm))
  rintro ⟨rfl,he,hh⟩
  exact same_of_head he ((head_iff hr).mpr hh)

theorem parallel_iff (hr : 2≤r) (hb : 3≤r ∨ 2≤m+n) (hs : 2≤s) (hc : 3≤s ∨ 2≤ i+j) :
    ParallelOrder (rowModel r m n) (rowModel s i j) ↔ r=s ∧ m=i ∧ n=j := by
  constructor
  · intro ho
    obtain ⟨rfl,_,hf⟩ := dimensions hr hb hs hc ho.order
    refine ⟨rfl,?_⟩
    rcases hf with hf|hf
    · exact hf
    obtain ⟨f,ht,hk⟩ := centered_parallel (row_critical hr m n)
      (row_center ..) (row_center ..) ho
    exact Frame.full ⟨ht,hr,same_height ht hr hf⟩ hk
  rintro ⟨rfl,rfl,rfl⟩
  exact ParallelOrder.refl _

end Rows

end OrderTypes

end Directions.Critical
