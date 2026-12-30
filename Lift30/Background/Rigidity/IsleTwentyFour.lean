module

public import Lift30.Background.Rigidity.IsleCertificate

/-!
# Exactly six balanced samples at order twenty-four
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
def reps24 : Finset (Finset ℕ) :=
  {{0,1,2,4,8,13,18},
   {0,1,2,4,8,15,20},
   {0,1,2,5,9,13,19}}

def pool24 : List ℕ :=
  [270615,1081623,533031,1057053,1082397,1115193]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem atlas24 : Atlas 24 7 20 reps24 pool24 := by
  constructor <;> decide +kernel

end Turn.Isle

end Directions
