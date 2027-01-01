/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Any.CGAnyBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A repeated power makes all multiplicative layers invariant as a set. -/

namespace ComplexGap

namespace AnyFill

open Fill

variable {q : ℂ} {n H : ℕ}

theorem repeat_period (hq : q≠0) (h : ¬Set.InjOn (fun i : ℕ => q^i) ↑(range n)) :
    ∃ m<n, 1≤m ∧ q^m=1 := by
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨i,hi,j,hj,he,hn⟩ := h
  have helper (a b : ℕ) (ha : a<n) (hl : b<a) (hh : q^a=q^b) :
      ∃ m<n, 1≤m ∧ q^m=1 := by
    refine ⟨a-b,by omega,by omega,?_⟩
    rw [pow_sub₀ q hq hl.le,hh,mul_inv_cancel₀ (pow_ne_zero _ hq)]
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact helper j i (mem_range.mp hj) hl he.symm
  exact helper i j (mem_range.mp hi) hl he

theorem closed (hq : q≠0) (h : ¬Set.InjOn (fun i : ℕ => q^i) ↑(range n))
    (Y : Finset ℂ) (t : ℂ) : edge (q*·) (block q Y n t) = 0 := by
  obtain ⟨m,hm,hp,he⟩ := repeat_period hq h
  rw [edge,card_eq_zero,sdiff_eq_empty_iff_subset]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨j,hj,y,hy,rfl⟩ := mem_block.mp hx
  rw [mem_block]
  cases j with
  | zero =>
    refine ⟨m-1,by omega,y,hy,?_⟩
    rw [pow_zero,div_one,div_eq_iff (pow_ne_zero _ hq),mul_right_comm,←pow_succ',
      Nat.sub_add_cancel hp,he,one_mul]
  | succ j =>
    refine ⟨j,by omega,y,hy,?_⟩
    rw [pow_succ',←mul_div_assoc,mul_div_mul_left _ _ hq]

theorem many_closed (hq : q≠0) (hn : 1≤n) (hH : 2≤H)
    (h : ¬Set.InjOn (fun i : ℕ => q^i) ↑(range n)) (j : ℕ) :
    ∃ B : Finset ℂ, B.card = j * volume q n H ∧
      H * edge (·+1) B ≤ B.card ∧ edge (q*·) B = 0 := by
  let X := shell hq hn hH
  induction j with
  | zero => exact ⟨∅,by simp [edge]⟩
  | succ j ih =>
    obtain ⟨B,hb,ht,hd⟩ := ih
    obtain ⟨t,hs,he⟩ := X.fresh B
    refine ⟨X.copy t ∪ B,?_,?_,?_⟩
    · rw [card_union_of_disjoint hs,hb,he,Nat.succ_mul,add_comm]
      rfl
    · rw [card_union_of_disjoint hs]
      apply le_trans (Nat.mul_le_mul_left H (edge_union _ _ _))
      rw [Nat.mul_add,he]
      exact Nat.add_le_add (translation X t) ht
    apply Nat.eq_zero_of_le_zero
    apply (edge_union _ _ _).trans
    unfold X
    rw [shell_copy,closed hq h,hd,add_zero]

end AnyFill

end ComplexGap

end Directions.Critical
