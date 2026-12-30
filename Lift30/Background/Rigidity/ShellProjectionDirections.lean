module

public import Lift30.Background.Rigidity.ShellProjectionPencil

/-!
# Testing the possible normal directions for a thirteen point projection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
open Multiplicative
variable {G : Type*} [AddCommGroup G] {A B : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ} {C : Set (Grid r)} {D : Set (Space r p)}
abbrev F13 := ZMod 13
abbrev Cube := Space 3 13

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def coord (i : Fin 3) : Cube →+ F13 where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

def base3 := piece 3 13

def slopes : Finset F13 := {3,4,9,10}

theorem slopes_size : slopes.card=4 := by decide
theorem base3_size : base3.card=13 := by decide +kernel
theorem base3_origin : 0∈base3 := by decide +kernel

def lin3 (s t : F13) := pencil (pencil (coord 0) (coord 1) s) (coord 2) t

theorem lin3_at (s t : F13) (x : Cube) : lin3 s t x=x 0+s*x 1+t*x 2 := rfl

theorem surviving : ∀ s t : F13, (base3.image (lin3 s t)).card=13 → (s,t)∈rows3 := by
  decide +kernel

theorem normals (s t : F13) (h : (base3.image (lin3 s t)).card=13) :
    s∈slopes ∧ t∈slopes :=
  (show ∀ a∈rows3, a.1∈slopes ∧ a.2∈slopes by decide +kernel) _ (surviving s t h)

theorem coord_surj (i : Fin 3) : Function.Surjective (coord i) :=
  fun x => ⟨fun _ => x,rfl⟩

theorem coord_bad (i : Fin 3) (hi : i=1 ∨ i=2) : ¬Set.InjOn (coord i) (↑base3) := by
  intro he
  have h : (base3.image (coord i)).card=13 := (card_image_of_injOn he).trans base3_size
  rcases hi with rfl|rfl <;> exact absurd h (by decide +kernel)

theorem yz_bad (t : F13) : ¬Set.InjOn (pencil (coord 1) (coord 2) t) (↑base3) := by
  intro he
  have h := (card_image_of_injOn he).trans base3_size
  exact (show ∀ k:F13, (base3.image (pencil (coord 1) (coord 2) k)).card≠13 by
    decide +kernel) t h

theorem all_lin3 (s t : F13) : Function.Surjective (lin3 s t) := by
  intro c
  refine ⟨![c,0,0],?_⟩
  simp [lin3_at]

theorem injective_slopes {s t : F13} (h : Set.InjOn (lin3 s t) (↑base3)) :
    s∈slopes ∧ t∈slopes := normals s t ((card_image_of_injOn h).trans base3_size)

theorem reorder (s t : F13) :
    pencil (pencil (coord 0) (coord 2) t) (coord 1) s=lin3 s t := by
  apply AddMonoidHom.ext
  intro x
  change x 0+t*x 2+s*x 1=x 0+s*x 1+t*x 2
  exact add_right_comm ..

end Shell.Flow

end Directions
