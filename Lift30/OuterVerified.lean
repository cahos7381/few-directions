/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterMinimum
public import Lift30.Thresholds.Spectrum

/-!
# Unconditional direction-minimizing families for real fields of bounded order
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

theorem all_verified :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s, OrderBound K t →
      N≤P.card → 4*t+1<P.card → 3≤s →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Catalogue K P s) :=
  all_catalogue five

theorem fixed_verified :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (P : Finset ℂ),
      N≤P.card → 4*periodBound K+1<P.card →
      IsLeast {m | FieldCount K P.card m} (fieldMinimum K P.card) ∧
      IsLeast {m | FrameCount K P.card m} (fieldMinimum K P.card) ∧
      (General P ∧ Over K P ∧ (lines P).card=fieldMinimum K P.card ↔
        Catalogue K P (best K P.card)) :=
  exact_fixed five

theorem budget_verified :
    ∃ N, ∀ d, 0<d → ∀ P : Finset ℂ, N≤P.card → 4*cap d+1<P.card →
      IsLeast {m | HasCount FieldCount P.card m d} (2*P.card-budgetSaving d P.card) ∧
      IsLeast {m | HasCount FrameCount P.card m d} (2*P.card-budgetSaving d P.card) ∧
      ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K], Module.finrank ℚ K≤d →
        (General P ∧ Over K P ∧ (lines P).card=2*P.card-budgetSaving d P.card ↔
          Catalogue K P (budgetSaving d P.card)) :=
  exact_budget five

theorem rational_verified :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ), OrderBound K 6 → N≤P.card →
      IsLeast {m | FrameCount K P.card m} (Arithmetic.minimum P.card) ∧
      IsLeast {m | FieldCount K P.card m} (Arithmetic.minimum P.card) ∧
      IsLeast {m | LatticeCount P.card m} (Arithmetic.minimum P.card) ∧
      (General P ∧ Over K P ∧ (lines P).card=Arithmetic.minimum P.card ↔ Winner K P) :=
  minima five

theorem lattice_verified :
    ∃ N, ∀ P : Finset ℂ, N≤P.card →
      ((∃ F : PlaneMap, General (P.image F) ∧ IntegerPoints (P.image F) ∧
        (lines (P.image F)).card=Arithmetic.minimum P.card) ↔ Winner ⊥ P) :=
  lattice_classes five
end Directions.BandGap.Lift.Drop.Gram.Three
