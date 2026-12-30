module

public import Lift30.Background.Rigidity.IsleCertificate

/-!
# The first extremal catalogues for five and six vertices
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
def reps11 : Finset (Finset ℕ) :=
  {{0,1,2,4,7}}

def pool11 : List ℕ :=
  [151,285]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem atlas11 : Atlas 11 5 10 reps11 pool11 := by
  constructor <;> decide +kernel

def reps19 : Finset (Finset ℕ) :=
  {{0,1,2,4,7,12},
   {0,1,2,6,10,13},
   {0,1,3,5,10,16}}

def pool19 : List ℕ :=
  [4247,9287,35079,16693,8537,16617]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem atlas19 : Atlas 19 6 15 reps19 pool19 := by
  constructor <;> decide +kernel

end Turn.Isle

end Directions
