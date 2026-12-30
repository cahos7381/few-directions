/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Specialize

/-!
# A modular test for large projective overlaps
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

def nums (i : Fin 5) : List ℕ :=
  if i = 0 then [0,2,4,6,12,16,22,30,38,44,48,54,56,58] else
  if i = 1 then [0,1,3,5,7,11,21,30,39,49,53,55,57,59] else
  if i = 2 then [0,7,11,17,21,25,27,30,33,35,39,43,49,53] else
  if i = 3 then [0,1,5,9,11,17,27,30,33,43,49,51,55,59] else
  [0,5,13,21,23,27,29,30,31,33,37,39,47,55]

theorem nums_ok (i : Fin 5) : (nums i).toFinset = labels i := by
  fin_cases i <;> decide +kernel

def key (a b c t : ℕ) : ℕ :=
  if a = t then 181 else tag a b c t

def shadow (L : List ℕ) (x y z : ℕ) : ℕ :=
  L.foldr (fun t n => (1 <<< (4 * key x y z t)) ||| n) 0

def score (i : Fin 5) (a b c m : ℕ) : ℕ :=
  (shadow (nums i) a b c &&& m) % 15

def rev (a : ℕ) := (60-a)%60

def ok (a c x y z : ℕ) : Bool :=
  (x == a && y == rev a && z == c) ||
  (x == rev a && y == a && z == rev c) ||
  (x == c && y == rev c && z == a) ||
  (x == rev c && y == c && z == rev a)

def scrutinize (i j : Fin 5) (r : Fin 4) (x y z : ℕ) : Bool :=
  let a := pin i r
  let c := mate i r
  x == y || x == z || y == z ||
    decide (score i a (rev a) c (shadow (nums j) x y z) < 10) ||
    (i == j && ok a c x y z)

def checkAll (j : Fin 5) : Bool :=
  (nums j).all fun x => (nums j).all fun y => (nums j).all fun z =>
    ([0,1,2,3,4] : List (Fin 5)).all fun i =>
      ([1,2,3] : List (Fin 4)).all fun r => scrutinize i j r x y z

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8000 in
theorem check_zero : checkAll 0 = true := by decide +kernel

end Fourteen.Packing
