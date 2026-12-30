module

public import Lift30.Background.Results.JamisonPressure

/-!
# Bit-parallel search with a running collision budget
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

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N+1, x => if x=0 then 0 else x%2+pop N (x/2)

def rotate (N i x : ℕ) := (x <<< i)%2^N ||| (x >>> (N-i))

def fee (N budget x : ℕ) :=
  if x=0 then 0 else if budget=0 then 1 else pop N x

/-- From {0,...,j-1}, add k vertices with at most b additional collisions. -/
def possible (N n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, _, _, _ => k==0
  | j+1, k, b, x, y =>
    if k=0 then true else if k>j+1 then false else
    let s := rotate N j x
    let t := fee N b (s &&& y)
    (decide (n*j≤N*(k-1)) && decide (t≤b) && possible N n j (k-1) (b-t) (x ||| 2^j) (y ||| s)) ||
      possible N n j k b x y

def test (N n m : ℕ) := possible N n N n (n.choose 2-m) 0 0

end Turn.Mask

end Directions
