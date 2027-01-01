/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderInventory

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Census

/-! Two simple sums give the exact number of family types at every
cardinality. The first few values for ordinary types are 1, 3, 8, 11, 15. -/

variable {N : ℕ}

def strips (full : Bool) (n : ℕ) :=
  ∑ i ∈ range n, (cap full (2+i) (n+1-(2+i)) + 1)

theorem ordinary_step (n : ℕ) : strips false (n+2) = strips false n + n + 3 := by
  unfold strips
  rw [sum_range_succ,sum_range_succ']
  have he : (∑ i ∈ range n, (cap false (2+(i+1)) (n+2+1-(2+(i+1)))+1)) =
      ∑ i ∈ range n, ((cap false (2+i) (n+1-(2+i))+1)+1) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp only [cap,Bool.false_eq_true,ite_false]
    omega
  rw [he,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  have ha : cap false (2+0) (n+2+1-(2+0)) = 1 := by simp [cap]
  have hb : cap false (2+(n+1)) (n+2+1-(2+(n+1))) = 0 := by simp [cap];omega
  rw [ha,hb]

theorem parallel_step (n : ℕ) : strips true (n+1) = strips true n + n + 1 := by
  unfold strips
  rw [sum_range_succ']
  have he : (∑ i ∈ range n, (cap true (2+(i+1)) (n+1+1-(2+(i+1)))+1)) =
      ∑ i ∈ range n, (cap true (2+i) (n+1-(2+i))+1) := by
    apply sum_congr rfl
    intro i _
    simp only [cap,ite_true]
    omega
  rw [he,show cap true (2+0) (n+1+1-(2+0))=n by simp [cap]]
  omega

theorem ordinary_sum : ∀ n : ℕ, (n+1)/2 + strips false n + 1 = n+1+(n+1)^2/4
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    rw [ordinary_step]
    have hh := ordinary_sum n
    have he : (n+2+1)^2 = (n+1)^2+4*(n+2) := by ring
    omega

theorem parallel_sum : ∀ n : ℕ, (n+1)/2 + strips true n + 1 = (n+1)^2/2+1
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    rw [parallel_step,parallel_step]
    have hh := parallel_sum n
    have he : (n+2+1)^2 = (n+1)^2+4*(n+2) := by ring
    omega

def familyCount (full : Bool) (N : ℕ) :=
  if N=2 then 1 else if N=3 then 3 else if full then N^2/2+1 else N+N^2/4

theorem count_forms (full : Bool) (hN : 2≤N) :
    (inventory full N).card = familyCount full N := by
  rw [inventory_card]
  by_cases hh : N=2
  · subst N;cases full <;> decide
  by_cases hh' : N=3
  · subst N;cases full <;> decide
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  rw [familyCount,ite_eq_right hh,ite_eq_right hh',rowStart,ite_eq_left (by omega),
    min_eq_right (by omega),sum_Ico_eq_sum_range,show n.succ+1-2=n by omega]
  cases full
  · exact ordinary_sum n
  exact parallel_sum n

end Census

end OrderTypes

end Directions.Critical
