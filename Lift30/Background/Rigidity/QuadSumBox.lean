module

public import Lift30.Background.Rigidity.QuadSumNormal

/-!
# Finite four-coordinate regions and change of variables
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
abbrev Quad := ℕ × ℕ × ℕ × ℕ
abbrev Rule := ℕ → ℕ → ℕ → ℕ → Prop
abbrev Change := ℕ → ℕ → ℕ → ℕ → Quad

def use4 {α : Type*} (f : ℕ → ℕ → ℕ → ℕ → α) (p : Quad) := f p.1 p.2.1 p.2.2.1 p.2.2.2

def area (N : ℕ) (P : Rule) :=
  let J := range (N+1)
  (J ×ˢ J ×ˢ J ×ˢ J).filter (use4 P)

theorem area_mem {P : Rule} : (i,j,k,v)∈area N P ↔
    i≤N ∧ j≤N ∧ k≤N ∧ v≤N ∧ P i j k v := by
  simp only [area,mem_filter,mem_product,mem_range,Nat.lt_succ_iff,use4,and_assoc]

theorem change_coord {X Y : Finset Quad} (f g : Change)
    (h₁ : ∀ i j k v, (i,j,k,v)∈X → f i j k v∈Y)
    (h₂ : ∀ i j k v, (i,j,k,v)∈Y → g i j k v∈X)
    (h₃ : ∀ i j k v, (i,j,k,v)∈X → use4 g (f i j k v)=(i,j,k,v))
    (h₄ : ∀ i j k v, (i,j,k,v)∈Y → use4 f (g i j k v)=(i,j,k,v)) :
    X.card=Y.card := by
  refine card_bij' (fun p _ => use4 f p) (fun p _ => use4 g p) ?_ ?_ ?_ ?_
  · exact fun _ h => h₁ _ _ _ _ h
  · exact fun _ h => h₂ _ _ _ _ h
  · exact fun _ h => h₃ _ _ _ _ h
  exact fun _ h => h₄ _ _ _ _ h

theorem split_region {X Y Z : Finset Quad}
    (h₁ : ∀ i j k v, (i,j,k,v)∈X ↔ (i,j,k,v)∈Y ∨ (i,j,k,v)∈Z)
    (h₂ : ∀ i j k v, (i,j,k,v)∈Y → (i,j,k,v)∉Z) :
    X.card=Y.card+Z.card := by
  have h : X=Y∪Z := by
    ext ⟨i,j,k,v⟩
    rw [h₁,mem_union]
  rw [h,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ => h₂ _ _ _ _

end Turn.Parts

end Directions
