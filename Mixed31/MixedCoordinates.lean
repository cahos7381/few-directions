/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricCoordinates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Coordinates with one algebraic axis and a finite phase group. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

/-- Multiplicative coordinates modulo the finite phases. -/
structure Coordinates (L : Finset ℂ) (u : ℂ) (q : Fin d → ℂ) (f : ℕ)
    (B : Finset (Grid (d+1))) : Prop where
  nonzero : ∀ x∈L, x≠0
  independent : AlgebraicIndependent ℚ⟮u⟯ q
  infinite : Infinite u
  base_ne : u≠0
  algebraic : IsAlgebraic ℚ u
  free : ∀ i : Fin (d+1), (Fin.cons u q : Fin (d+1) → ℂ) i∈Shape.generated L
  pos : 0<f
  roots : ∀ x : ℂ, x^f=1 → x∈Shape.generated L
  origin : 0∈B
  generate : AddSubgroup.closure (B : Set (Grid (d+1))) = ⊤
  cover : ∀ x∈L, ∃ b∈B, ∃ τ : ℂ, τ^f=1 ∧ x=τ*mono (Fin.cons u q) b
  realized : ∀ b∈B, ∃ x∈L, ∃ τ : ℂ, τ^f=1 ∧ x=τ*mono (Fin.cons u q) b

end Mixed

end ComplexGap

end Directions.Critical
