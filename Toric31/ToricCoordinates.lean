/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelLaurent
public import Toric31.Growth.CGShapeGroup
public import Profile31.Types.TypeLaurent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}

/-- Multiplicative coordinates for a finite generating set, including all finite phases. -/
structure Coordinates (L : Finset ℂ) (q : Fin d → ℂ) (f : ℕ)
    (B : Finset (Grid d)) : Prop where
  nonzero : ∀ x∈L, x≠0
  independent : AlgebraicIndependent ℚ q
  free : ∀ i, q i∈Shape.generated L
  pos : 0<f
  roots : ∀ x : ℂ, x^f=1 → x∈Shape.generated L
  origin : 0∈B
  generate : AddSubgroup.closure (B : Set (Grid d)) = ⊤
  cover : ∀ x∈L, ∃ b∈B, ∃ τ : ℂ, τ^f=1 ∧ x=τ*mono q b
  realized : ∀ b∈B, ∃ x∈L, ∃ τ : ℂ, τ^f=1 ∧ x=τ*mono q b


end Toric

end ComplexGap

end Directions.Critical
