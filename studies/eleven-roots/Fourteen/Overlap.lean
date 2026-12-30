/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Automorphisms
public import Fourteen.Gap

/-!
# Ten common roots determine an extremal configuration
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen

open Complex _root_.Fourteen.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

def alignedLabels (i j : Fin 5) (k : ℕ) : Finset ℕ :=
  (labels i).filter fun a => (k+a)%60 ∈ labels j

set_option maxHeartbeats 18000000 in
theorem ten_labels (i j : Fin 5) :
    ∀ k : Fin 60, 10 ≤ (alignedLabels i j k.val).card → i = j ∧ k.val = 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end Fourteen
