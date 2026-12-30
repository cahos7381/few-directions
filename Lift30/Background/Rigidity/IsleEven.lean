module

public import Lift30.Background.Rigidity.IsleCertificate

/-!
# Nine extremal seven-point classes at order twenty-eight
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
def reps28 : Finset (Finset ℕ) :=
  {{0,1,2,4,8,15,20},
   {0,1,2,5,9,17,23},
   {0,1,2,7,10,14,18},
   {0,1,3,5,10,17,25},
   {0,1,3,8,12,16,22},
   {0,1,3,9,14,21,25},
   {0,1,4,7,14,16,24},
   {0,1,4,8,10,15,20},
   {0,1,5,7,9,18,21}}

def pool28 : List ℕ :=
  [1081623,8520231,279687,9506823,4264203,16859283,1082643,2359971,16912413,4326477,8946189,8454453,590613,8652357,16843833,1057113,16912473,2623689,17827593,1313073,2163153,1065873,2164113,16806033,461073]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem atlas28 : Atlas 28 7 21 reps28 pool28 := by
  constructor <;> decide +kernel

end Turn.Isle

end Directions
