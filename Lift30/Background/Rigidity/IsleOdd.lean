module

public import Lift30.Background.Rigidity.IsleCertificate

/-!
# The two seven-point classes at order twenty-nine
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Isle

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Mask
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
variable {pool : List ℕ} {W : Finset (Finset ℕ)}
def reps29 : Finset (Finset ℕ) :=
  {{0,1,2,5,9,18,24},
   {0,1,9,12,15,17,19}}

def pool29 : List ℕ :=
  [17039911,787605,3147081,1065873]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem atlas29 : Atlas 29 7 21 reps29 pool29 := by
  constructor <;> decide +kernel

end Turn.Isle

end Directions
