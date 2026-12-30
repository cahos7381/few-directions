module

public import Lift30.Background.Groups.CyclicAuditCode

/-!
# Translating chord labels by a rotation of the mask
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

def addAt (N i : ℕ) (A : Finset ℕ) := A.image fun j => (i+j)%N
def labels (N : ℕ) (A : Finset ℕ) := (sums A).image (·%N)

theorem mod_once (hi : i<N) (hj : j<N) :
    (i+j)%N=if i+j<N then i+j else i+j-N := by
  split
  · rename_i h
    exact Nat.mod_eq_of_lt h
  rw [Nat.mod_eq_sub_mod (by omega : i+j≥N),Nat.mod_eq_of_lt (by omega)]

theorem addAt_size (hi : i<N) (hA : A⊆range N) : (addAt N i A).card=A.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  simp only at he
  rw [mod_once hi (mem_range.mp (hA hx)),mod_once hi (mem_range.mp (hA hy))] at he
  have := mem_range.mp (hA hx)
  have := mem_range.mp (hA hy)
  split_ifs at he <;> omega

theorem rotate_ok (h : Represents u A) (hA : A⊆range N) (hi : i<N) :
    Represents (rotate N i u) (addAt N i A) := by
  intro j
  simp only [rotate,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,h (j-i),h (N-i+j),addAt,mem_image]
  constructor
  · rintro (⟨hj,hl,ha⟩|ha)
    · exact ⟨_,ha,by rw [Nat.mod_eq_of_lt (by omega)];omega⟩
    have := mem_range.mp (hA ha)
    exact ⟨_,ha,by rw [mod_once hi this,ite_eq_right (by omega)];omega⟩
  rintro ⟨k,hk,he⟩
  have := mem_range.mp (hA hk)
  rw [mod_once hi this] at he
  split at he
  · exact .inl ⟨by omega,by omega,by rwa [show j-i=k by omega]⟩
  exact .inr (by rwa [show N-i+j=k by omega])

theorem label_step (ha : i∉A) :
    labels N (insert i A)=labels N A∪addAt N i A := by
  rw [labels,Run.sums_insert ha,image_union,image_image];rfl

end Turn.Mask

end Directions
