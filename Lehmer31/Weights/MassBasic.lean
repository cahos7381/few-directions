/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.AlphabetBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! Multiplicative Mahler measure of a real algebraic integer. -/

def mass (q : ℝ) : ℝ :=
  ((((minpoly ℤ q).map (algebraMap ℤ ℂ)).roots).map (fun z => max (1:ℝ) ‖z‖)).prod

def RealLehmer : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∀ q : ℝ, 1 < q → IsIntegral ℤ q → b ≤ mass q

end MeasureGrowth

end Directions.Critical
