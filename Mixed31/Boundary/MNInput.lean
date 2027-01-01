/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelDeficit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Local geometric input for an algebraic multiplier. -/

open scoped Pointwise

structure Cover (K : IntermediateField ℚ ℂ) (u : ℂ) (ρ : ℝ) (D c m : ℕ) (T : Finset ℂ) where
  S : Set ℂ
  W : Set ℂ
  zero : 0∈S
  small : ∀ x∈S, x∈K
  nested : ∀ x∈S, u⁻¹*x∈S
  wide : S⊆W
  colour : ℂ → Fin D
  clique : ∀ x∈W, ∀ y∈W, colour x=colour y → x-y∈S
  offsets : ∀ a∈T, ∀ s∈S, (u^m)⁻¹*(s+a)∈W
  pack : ∀ a∈T, (T.filter fun y => a-y∈S-S).card≤(m+1)^c
  nonempty : T.Nonempty
  mass : (m:ℝ)*ρ ≤ Real.log T.card

end Directions.Critical.ComplexGap.Mixed.Neigh
