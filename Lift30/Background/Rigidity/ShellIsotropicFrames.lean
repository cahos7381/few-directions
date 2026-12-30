module

public import Lift30.Background.Rigidity.ShellIsotropicTest

/-!
# The axial and sign test vectors in dimension two and four
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B W : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ}
variable {C : Set (Grid r)} {D : Set (Space r p)}
def norm5 (x : Space r 5) : ZMod 5 := ∑ i, x i^2

def recover (x : Space r 5) : Space r 5 := fun i =>
  if r=4 ∧ ∀ j, x j≠0 then (if x i^2=1 then x i else 3*x i)
  else (if x i^2=4 then -x i else 0)

def targets2 : Finset (Space 2 5) :=
  {![0,0], ![2,0], ![3,0], ![0,2],
   ![0,3]}

def targets4 : Finset (Space 4 5) :=
  {![0,0,0,0], ![2,0,0,0], ![3,0,0,0], ![0,2,0,0],
   ![0,3,0,0], ![0,0,2,0], ![0,0,3,0], ![0,0,0,2],
   ![0,0,0,3], ![1,1,1,1], ![4,1,1,1], ![1,4,1,1],
   ![4,4,1,1], ![1,1,4,1], ![4,1,4,1], ![1,4,4,1],
   ![4,4,4,1], ![1,1,1,4], ![4,1,1,4], ![1,4,1,4],
   ![4,4,1,4], ![1,1,4,4], ![4,1,4,4], ![1,4,4,4],
   ![4,4,4,4]}

def stencil2 : Finset (Space 2 5) :=
  {![0,0], ![1,1], ![4,1], ![1,4],
   ![4,4]}

def stencil4 : Finset (Space 4 5) :=
  {![0,0,0,0], ![1,1,0,0], ![4,1,0,0], ![1,4,0,0],
   ![4,4,0,0], ![1,0,1,0], ![4,0,1,0], ![1,0,4,0],
   ![4,0,4,0], ![0,1,1,0], ![0,4,1,0], ![0,1,4,0],
   ![0,4,4,0], ![1,0,0,1], ![4,0,0,1], ![1,0,0,4],
   ![4,0,0,4], ![0,1,0,1], ![0,4,0,1], ![0,1,0,4],
   ![0,4,0,4], ![0,0,1,1], ![0,0,4,1], ![0,0,1,4],
   ![0,0,4,4]}

theorem target_size2 : targets2.card=5 := by decide +kernel
theorem target_size4 : targets4.card=25 := by decide +kernel

theorem stencil_two : piece 2 5=stencil2 := by decide +kernel

theorem stencil_four : piece 4 5=stencil4 := by decide +kernel

end Shell.Flow

end Directions
