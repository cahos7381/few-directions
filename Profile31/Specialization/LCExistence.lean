/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCEquation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Principal equation for an algebraically dependent multiplier. -/

theorem principal_exists {d : ℕ} {q : Fin d → ℂ} {u : ℂ}
    (hq : AlgebraicIndependent ℚ q) (hu : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) u) :
    ∃ P, Principal q u P :=
  Equation.principal hq hu

end ComplexGap

end Directions.Critical
