/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountTable

/-!
# A small exact enumeration over subsets of fourteen labels
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


namespace Count

/-- Compare the omitted set with all its translates in binary order. -/
def score (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^(f x) + score f xs

def test (gal : Bool) (i : Fin 5) (xs : List ℕ) : Bool :=
  let v := score id xs
  (powers gal i).all fun k => ([0,1,2,3] : List (Fin 4)).all fun j =>
    decide (v ≤ score (act i k j) xs)

/-- Branch only on the omitted labels. -/
def select (P : List ℕ → Bool) (d : ℕ) (L : List ℕ) : ℕ :=
  match d,L with
  | 0,_ => if P [] then 1 else 0
  | _+1,[] => 0
  | n+1,x::xs => select P (n+1) xs + select (fun ys => P (x::ys)) n xs
termination_by structural L

def tally (gal : Bool) (i : Fin 5) (d : ℕ) : ℕ := select (test gal i) d (alphabet i)

end Count

end Fourteen
