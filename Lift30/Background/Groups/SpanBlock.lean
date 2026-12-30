module

public import Lift30.Background.Results.JamisonBasis

/-!
# Complete distinct sums and complete mixed sums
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

/-- A complete basis with two prescribed fringes. Its largest index is d. -/
structure EndBlock (A : Finset ℕ) (a d : ℕ) : Prop where
  width : 3≤a
  lower : a≤d
  start : range a⊆A
  finish : Ico (d+1-a) (d+1)⊆A
  bound : A⊆range (d+1)
  cover : sums A=Icc 1 (2*d-1)

/-- A mixed sum may use two equal indices before separating the blocks. -/
structure Mixed (A B : Finset ℕ) (d e : ℕ) : Prop where
  bound : B⊆range (e+1)
  cover : ∀ s, s≤d+e → ∃ i∈A, ∃ j∈B, i+j=s

def place (A : Finset ℕ) (u : ℕ) := A.image (u+·)

def site (d e z i : ℕ) := min (2*d+i*(d+e+1)) (z-e-1)

def joined (A B : Finset ℕ) (d e z l : ℕ) :=
  (A ∪ place A z) ∪ (range l).biUnion (fun i => place B (site d e z i))

theorem place_mem (h : i∈A) (u : ℕ) : u+i∈place A u := mem_image_of_mem _ h

theorem front : A⊆joined A B d e z l := subset_union_left.trans subset_union_left

theorem back : place A z⊆joined A B d e z l := subset_union_right.trans subset_union_left

theorem amid (hi : i<l) : place B (site d e z i)⊆joined A B d e z l := by
  intro x hx
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩)

theorem joined_card (A B d e z l) : (joined A B d e z l).card≤2*A.card+l*B.card := by
  have hb : ((range l).biUnion (fun i => place B (site d e z i))).card≤l*B.card := by
    apply card_biUnion_le.trans
    suffices h : (∑ i∈range l, (place B (site d e z i)).card)≤∑ _i∈range l, B.card by
      simpa using h
    exact sum_le_sum (fun _ _ => card_image_le)
  apply (card_union_le _ _).trans
  have ha := card_union_le A (place A z)
  have hp : (place A z).card≤A.card := card_image_le
  omega

end Turn.Join

end Directions
