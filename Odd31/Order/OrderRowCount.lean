/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderClassify

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Census

/-! Codes from r outer points per row and k positive middle points.
When only the order type is retained, the visible parts of the chains
have capacities floor((r-1)/2) and floor(r/2). -/

variable {full : Bool} {N r s k m n a b : ℕ} {t : FamilyCode}

def cap (full : Bool) (r k : ℕ) := if full then k else min k (r-1)

def entry (full : Bool) (r k a : ℕ) : FamilyCode :=
  .rows r k (if full then a else min a ((r-1)/2))
    (if full then k-a else min (min k (r-1)-a) (r/2))

def rowSet (full : Bool) (r k : ℕ) : Finset FamilyCode :=
  (range (cap full r k+1)).image (entry full r k)

theorem entry_inj (full : Bool) (r k : ℕ) :
    Set.InjOn (entry full r k) (↑(range (cap full r k+1)) : Set ℕ) := by
  intro a ha b hb he
  rw [mem_coe,mem_range,cap] at ha hb
  rw [entry,entry,FamilyCode.rows.injEq] at he
  cases full <;> simp only [Bool.false_eq_true,ite_true,ite_false] at ha hb he <;> omega

theorem card_rows (full : Bool) (r k : ℕ) : (rowSet full r k).card = cap full r k + 1 := by
  rw [rowSet,card_image_of_injOn (entry_inj full r k),card_range]

theorem entry_realized (ha : a ≤ cap full r k) (hr : 2≤r) :
    ∃ m n : ℕ, m+n=k ∧ rowCode full r m n = entry full r k a := by
  cases full with
  | true =>
    change a≤k at ha
    exact ⟨a,k-a,by omega,by simp [rowCode,entry,show a+(k-a)=k by omega]⟩
  | false =>
    change a ≤ min k (r-1) at ha
    by_cases hx : a ≤ (r-1)/2
    · refine ⟨a,k-a,by omega,?_⟩
      simp [rowCode,entry]
      omega
    let b := min k (r-1) - a
    refine ⟨k-b,b,by unfold b;omega,?_⟩
    simp [rowCode,entry,b]
    omega

theorem code_mem (full : Bool) (hr : 2≤r) (m n : ℕ) :
    rowCode full r m n ∈ rowSet full r (m+n) := by
  rw [rowSet,mem_image]
  cases full with
  | true =>
    refine ⟨m,mem_range.mpr (by simp [cap]),?_⟩
    simp [entry,rowCode]
  | false =>
    by_cases hx : m ≤ (r-1)/2
    · refine ⟨m,mem_range.mpr (by simp [cap];omega),?_⟩
      simp [entry,rowCode]
      omega
    let a := min (m+n) (r-1) - min n (r/2)
    refine ⟨a,mem_range.mpr (by simp [cap,a]),?_⟩
    simp [entry,rowCode,a]
    omega

theorem mem_rows (hr : 2≤r) :
    t ∈ rowSet full r k ↔ ∃ m n : ℕ, m+n=k ∧ t = rowCode full r m n := by
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨m,n,he,ht⟩ := entry_realized (Nat.le_of_lt_succ (mem_range.mp ha)) hr
    exact ⟨m,n,he,ht.symm⟩
  rintro ⟨m,n,rfl,rfl⟩
  exact code_mem full hr m n

end Census

end OrderTypes

end Directions.Critical
