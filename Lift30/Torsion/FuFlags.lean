/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuTwenty

/-!
# Galois action on the twenty choices of a deleted point
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

variable {a b : Fin 4}

def class13 (i : Fin 5) (a : Fin 4) : Fin 7 :=
  if i = 0 then (if a = 0 then 0 else if a = 3 then 2 else 1)
  else ⟨3+a.val,by omega⟩

def acted (i : Fin 5) (k : ℕ) := k*phase i%60

def target13 (i : Fin 5) (k : ℕ) : Fin 5 :=
  let u := acted i k % 30
  let d := min u (30-u)
  if i = 0 then 0 else if d = 1 then 1 else if d = 7 then 2 else if d = 11 then 3 else 4

def turn13 (i : Fin 5) (k : ℕ) : ℕ :=
  if i = 0 then (if k%5 = 1 ∨ k%5 = 4 then 0 else 30) else
    if acted i k < 15 ∨ 45 < acted i k then 0 else 30

def slot13 (i : Fin 5) (k : ℕ) (a : Fin 4) : Fin 4 :=
  if i = 0 ∧ turn13 i k = 30 then
    (if a = 1 then 2 else if a = 2 then 1 else a) else a

set_option maxHeartbeats 9000000 in
theorem flag_table (i : Fin 5) :
    ∀ k : Fin 60, k.val.Coprime 60 →
      (∀ n ∈ labels i, (turn13 i k.val+k.val*n)%60 ∈ labels (target13 i k.val)) ∧
      ∀ a, (turn13 i k.val+k.val*pin i a)%60 ∈
        block (target13 i k.val) (slot13 i k.val a) ∧
          class13 i a = class13 (target13 i k.val) (slot13 i k.val a) := by
  fin_cases i <;> decide +kernel

def representative13 (r : Fin 7) : Fin 5 × Fin 4 :=
  if r.val < 3 then (0, if r = 0 then 0 else if r = 1 then 1 else 3)
  else (1,⟨r.val-3,by omega⟩)

theorem class_repr13 (r : Fin 7) :
    class13 (representative13 r).1 (representative13 r).2 = r := by
  fin_cases r <;> decide

/-- A conjugation taking any of the twenty ordinary classes to its
designated representative. -/
theorem reach13 (i : Fin 5) (a : Fin 4) :
    ∃ k : Fin 60, k.val.Coprime 60 ∧
      (target13 i k.val,slot13 i k.val a) = representative13 (class13 i a) := by
  fin_cases i <;> fin_cases a <;> decide +kernel

end Directions.BandGap.Lift.Fu
