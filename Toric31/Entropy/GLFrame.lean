/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.LabelMain
public import Toric31.Boundary.IsoWeight

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

/-- Affine tests for arbitrary finite sets of Laurent exponents. The cost
of accessing the individual basis generators is tracked separately. -/
structure Frame (B : Finset (Grid d)) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (A : Finset ℂ) (C L e : ℕ) where
  independent : AlgebraicIndependent ℚ q
  vectors : LinearIndependent (field q) v
  step : ∀ j, Step A (C*e) (v j)
  cheap : ∀ i, Action A (L*e) (q i)
  target : Finset ℂ
  bound : target.card ≤ A.card+e
  offset : B → ℂ
  into : ∀ b : B, A.image (fun x => mono q b.val*x+offset b) ⊆ target

end Label.General

end ComplexGap


end Directions.Critical
