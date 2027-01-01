/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.AngularGate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection Rank.Wild.Drawing
open scoped Pointwise

variable {P Z : Finset ℂ} {E : Finset (ℂ × ℂ)} {x y z u p : ℂ}
  {H S T k K q D L J b B : ℕ} {A F Λ α : ℝ}

/-- A product in comparable horizontal units, with controlled span
in the true (ambient) list of directions. -/
structure Patch (P X Y : Finset ℂ) (C : ℕ) : Prop where
  left : X ⊆ P
  right : Y ⊆ P
  nonemptyX : X.Nonempty
  nonemptyY : Y.Nonempty
  separated : ∃ r : ℝ, r ≠ 0 ∧ ∀ x ∈ X, ∀ y ∈ Y,
    1 ≤ (y.re - x.re)/r ∧ (y.re - x.re)/r ≤ 4
  sizes : max X.card Y.card ≤ C * min X.card Y.card
  large : P.card ≤ C * (min X.card Y.card)^2
  ordinal : ∀ x ∈ X, ∀ y ∈ Y, ∀ u ∈ X, ∀ v ∈ Y,
    tick P x y ≤ tick P u v + C * min X.card Y.card

abbrev Products := Finset (Finset ℂ × Finset ℂ)

/-- For each retained root one of the products covers all admissible
nearby observers at that root. No assumption on unselected edges. -/
structure Atlas (P : Finset ℂ) (U : Finset (ℂ × ℂ)) (F : Products)
    (W C : ℕ) : Prop where
  patch : ∀ z ∈ F, Patch P z.1 z.2 C
  weight : (∑ z ∈ F, z.1.card * z.2.card) ≤ C * P.card^2
  width : P.card ≤ W^4
  cover : ∀ ⦃x y : ℂ⦄, (x,y) ∈ U → ∃ z ∈ F, x ∈ z.1 ∧ y ∈ z.2 ∧
    ∀ p : ℂ, (x,p) ∈ U → Close W (tick P x y) (tick P x p) → p ∈ z.2

def HasAtlas (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (C : ℕ) : Prop :=
  ∃ U ⊆ E, P.card^2 ≤ C * U.card ∧ ∃ F W, Atlas P U F W C

def Localization (P : ℕ → Finset ℂ) : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ᶠ n in atTop,
    ∀ E ⊆ (P n).offDiag, (P n).card^2 ≤ q * E.card → HasAtlas (P n) E C

end Directions.BandGap.Lift.Angles
