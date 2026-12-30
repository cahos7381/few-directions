/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Flags

/-!
# Label permutations for the ordinary and semilinear counts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen

namespace Count

def alphabet (i : Fin 5) : List ℕ :=
  if i=0 then [0,2,4,6,12,16,22,30,38,44,48,54,56,58] else
  if i=1 then [0,1,3,5,7,11,21,30,39,49,53,55,57,59] else
  if i=2 then [0,7,11,17,21,25,27,30,33,35,39,43,49,53] else
  if i=3 then [0,1,5,9,11,17,27,30,33,43,49,51,55,59] else
  [0,5,13,21,23,27,29,30,31,33,37,39,47,55]

/-- Labels matched by chord exchange. -/
def bow (i : Fin 5) (n : ℕ) : ℕ :=
  if i=0 then
    if n=0 then 30 else if n=2 then 38 else if n=4 then 44 else
    if n=6 then 48 else if n=12 then 54 else if n=16 then 56 else
    if n=22 then 58 else if n=30 then 0 else if n=38 then 2 else
    if n=44 then 4 else if n=48 then 6 else if n=54 then 12 else
    if n=56 then 16 else if n=58 then 22 else 0
  else if i=1 then
    if n=0 then 30 else if n=1 then 39 else if n=3 then 49 else
    if n=5 then 53 else if n=7 then 55 else if n=11 then 57 else
    if n=21 then 59 else if n=30 then 0 else if n=39 then 1 else
    if n=49 then 3 else if n=53 then 5 else if n=55 then 7 else
    if n=57 then 11 else if n=59 then 21 else 0
  else if i=2 then
    if n=0 then 30 else if n=7 then 33 else if n=11 then 35 else
    if n=17 then 39 else if n=21 then 43 else if n=25 then 49 else
    if n=27 then 53 else if n=30 then 0 else if n=33 then 7 else
    if n=35 then 11 else if n=39 then 17 else if n=43 then 21 else
    if n=49 then 25 else if n=53 then 27 else 0
  else if i=3 then
    if n=0 then 30 else if n=1 then 27 else if n=5 then 17 else
    if n=9 then 11 else if n=11 then 9 else if n=17 then 5 else
    if n=27 then 1 else if n=30 then 0 else if n=33 then 59 else
    if n=43 then 55 else if n=49 then 51 else if n=51 then 49 else
    if n=55 then 43 else if n=59 then 33 else 0
  else
    if n=0 then 30 else if n=5 then 29 else if n=13 then 27 else
    if n=21 then 23 else if n=23 then 21 else if n=27 then 13 else
    if n=29 then 5 else if n=30 then 0 else if n=31 then 55 else
    if n=33 then 47 else if n=37 then 39 else if n=39 then 37 else
    if n=47 then 33 else if n=55 then 31 else 0

def neg (n : ℕ) : ℕ := (60-n)%60

def powers (gal : Bool) (i : Fin 5) : List ℕ :=
  if gal then
    if i=0 then [1,7,11,13,17,19,23,29,31,37,41,43,47,49,53,59] else [1,29,31,59]
  else [1]

def rotate (i : Fin 5) (k n : ℕ) : ℕ := (turn13 i k+k*n)%60

def perm (i : Fin 5) (j : Fin 4) (n : ℕ) : ℕ :=
  if j=0 then n else if j=1 then neg n else if j=2 then bow i n else bow i (neg n)

def act (i : Fin 5) (k : ℕ) (j : Fin 4) (n : ℕ) : ℕ :=
  perm i j (rotate i k n)

theorem alpha (i : Fin 5) : (alphabet i).Nodup ∧ (alphabet i).toFinset = labels i := by
  fin_cases i <;> decide +kernel

theorem turns (i : Fin 5) (a : Fin 4) :
    bow i (pin i a) = mate i a ∧ bow i (mate i a) = pin i a ∧
    bow i (neg (pin i a)) = neg (mate i a) ∧ bow i (neg (mate i a)) = neg (pin i a) := by
  fin_cases i <;> fin_cases a <;> decide +kernel

theorem one (i : Fin 5) : target13 i 1=i ∧ turn13 i 1=0 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem powers_iff (gal : Bool) (i : Fin 5) (k : ℕ) :
    k ∈ powers gal i ↔ k < 60 ∧ k.Coprime 60 ∧ target13 i k = i ∧ (gal=true ∨ k=1) := by
  have ha (gal : Bool) (i : Fin 5) : ∀ k ∈ powers gal i, k < 60 := by
    cases gal <;> fin_cases i <;> decide
  by_cases hk : k < 60
  · have he (gal : Bool) (i : Fin 5) : ∀ k : Fin 60,
        k.val ∈ powers gal i ↔ k.val.Coprime 60 ∧ target13 i k.val = i ∧ (gal=true ∨ k.val=1) := by
      cases gal <;> fin_cases i <;> decide +kernel
    simpa only [hk,true_and] using he gal i ⟨k,hk⟩
  exact iff_of_false (fun h => hk (ha _ _ k h)) (fun h => hk h.1)

end Count

end Fourteen
