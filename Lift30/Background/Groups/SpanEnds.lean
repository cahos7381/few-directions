module

public import Lift30.Background.Groups.SpanJoin

/-!
# Ends with shorter outside gaps for distinct summands
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

def leftPos (a b : ℕ) := (b+2)*a-3
def lengthD (a b : ℕ) := (b+3)*a-4
def E (a : ℕ) := (a-1)^2
def frame (a b : ℕ) := strip a b (leftPos a b)
def slant (a : ℕ) := (range a).image (fun j => j*(a-1))

theorem end_length (ha : 3≤a) (b : ℕ) :
    a≤leftPos a b ∧ leftPos a b+3=2*a+b*a ∧ leftPos a b+a=lengthD a b+1 := by
  unfold leftPos lengthD
  rw [add_mul,add_mul]
  omega

theorem frame_end (ha : 3≤a) (b : ℕ) : EndBlock (frame a b) a (lengthD a b) := by
  obtain ⟨hl,hb,hd⟩ := end_length ha b
  unfold frame
  have hh := strip_sub (b:=b) (by omega : 2≤a) hl
  refine ⟨ha,by omega,low_sub,?_,by rwa [hd] at hh,?_⟩
  · rw [←hd,show leftPos a b+a-a=leftPos a b by omega]
    exact high_sub
  have he := covered ha hl hb.le (Subset.refl _) hh
  rwa [hd,show 2*(lengthD a b+1)-3=2*lengthD a b-1 by omega] at he

theorem exact_peg (ha : 3≤a) (hi : i<b) : 2*a-2+i*a∈frame a b := by
  have h := (end_length ha b).2.1
  have he : i*a+a≤b*a := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  have ht : peg a (leftPos a b) i=2*a-2+i*a := by unfold peg;omega
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,ht⟩)

theorem slant_size (a : ℕ) : (slant a).card≤a :=
  card_image_le.trans (card_range _).le

theorem slant_bound (a : ℕ) : slant a⊆range (E a+1) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [E,sq,mem_range]
  have := mem_range.mp hj
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))

end Turn.Join

end Directions
