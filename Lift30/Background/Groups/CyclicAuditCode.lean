module

public import Lift30.Background.Groups.CyclicAuditBits

/-!
# The semantics of integer masks and of the bounded population count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}

def Represents (u : ℕ) (A : Finset ℕ) := ∀ i, u.testBit i=true ↔ i∈A

theorem zero : Represents 0 ∅ := by
  intro i
  simp

theorem one (i : ℕ) : Represents (2^i) {i} := by
  intro j
  simp [Nat.testBit_two_pow,eq_comm]

theorem combine (h : Represents u A) (h' : Represents v B) :
    Represents (u ||| v) (A∪B) := by
  intro i
  simp only [Nat.testBit_or,Bool.or_eq_true,h i,h' i,mem_union]

theorem meet (h : Represents u A) (h' : Represents v B) :
    Represents (u &&& v) (A∩B) := by
  intro i
  simp only [Nat.testBit_and,Bool.and_eq_true,h i,h' i,mem_inter]

theorem push (h : Represents u A) (i : ℕ) :
    Represents (u ||| 2^i) (insert i A) := by
  have ht := combine h (one i)
  rwa [union_comm,singleton_union] at ht

theorem weight (N u : ℕ) : pop N u=∑ i∈range N, if u.testBit i then 1 else 0 := by
  induction N generalizing u with
  | zero => simp [pop]
  | succ N ih =>
    by_cases hx : u=0
    · subst u; simp [pop]
    rw [pop,ite_eq_right hx,ih,sum_range_succ']
    simp only [Nat.testBit_zero,decide_eq_true_eq,Nat.testBit_div_two]
    rw [add_comm]
    split <;> omega

theorem pop_eq (h : Represents u A) (hs : A⊆range N) : pop N u=A.card := by
  rw [weight,←card_filter]
  congr 1
  ext i
  rw [mem_filter,h]
  exact and_iff_right_of_imp (fun hi => hs hi)

end Turn.Mask

end Directions
