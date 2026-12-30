/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.SecantFrame

/-!
# A triangular frame of labelled directions
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Lift30

variable {I J : Type*}

def MarkedFrame (v u : I → ℝ) (τ : J → ℝ) (E : I → I → J → Prop)
    (W : Set J) (P : Set I) : Prop :=
  ∃ H : Set I, (∃ a ∈ H, ∃ b ∈ H, a ≠ b) ∧
    (∀ i ∈ H, ∀ j ∈ H, i ≠ j → ∃ k ∈ W, E i j k) ∧
    (∀ i ∈ H, ∀ j ∈ H, ∀ l ∈ H, i ≠ j → i ≠ l → j ≠ l →
      secTime v u i j ≠ secTime v u i l) ∧
    (∀ p ∈ P, ∃ i ∈ H, ∃ j ∈ H, ∃ k ∈ W, ∃ l ∈ W, E p i k ∧ E p j l ∧ τ k ≠ τ l)

end Lift30
