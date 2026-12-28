module

public import Directions.Coordinates.Mantle27LiteralThreshold
public import Directions.JamisonSharpRigidity

/-!
# Sharp rigidity with Cartesian slopes and trigonometric vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Literal

theorem jamison_literal : Literal.SharpRigidity :=
  Literal.sharp_rigidity_of_project jamison_sharp_threshold

theorem jamison_explicit :
    (∃ N : ℕ, ∀ n m : ℕ, ∀ P : Finset ℂ,
      P.card = n → (slopes P).card = m → NoThreeCollinear P → N ≤ n →
      (m : ℝ) < 3 * ((n : ℝ) - 1) / 2 → 3 ≤ m ∧ AffineRegularSubset P m) ∧
    Set.Infinite {n : ℕ | ∃ m : ℕ, ∃ P : Finset ℂ,
      P.card = n ∧ (slopes P).card = m ∧ NoThreeCollinear P ∧
      (m : ℝ) = 3 * ((n : ℝ) - 1) / 2 ∧ ¬ AffineRegularSubset P m} :=
  Literal.explicit_of_project jamison_sharp_threshold

end Directions
