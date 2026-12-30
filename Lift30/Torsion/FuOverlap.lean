/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuAutomorphisms
public import Lift30.Torsion.FuGap

/-!
# Ten common roots determine an extremal configuration
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

def alignedLabels (i j : Fin 5) (k : ℕ) : Finset ℕ :=
  (labels i).filter fun a => (k+a)%60 ∈ labels j

set_option maxHeartbeats 18000000 in
theorem ten_labels (i j : Fin 5) :
    ∀ k : Fin 60, 10 ≤ (alignedLabels i j k.val).card → i = j ∧ k.val = 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end Directions.BandGap.Lift.Fu
