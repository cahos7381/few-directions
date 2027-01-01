/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Occupancy.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Centres of odd direction-critical configurations. -/

/-- The points on the open ray of direction v from o. -/
def rayPts (P : Finset ℂ) (o v : ℂ) : Finset ℂ :=
  P.filter fun p => ∃ t : ℝ, 0 < t ∧ p = o + t • v

@[simp] theorem mem_rayPts {P : Finset ℂ} {o v p : ℂ} :
    p ∈ rayPts P o v ↔ p ∈ P ∧ ∃ t : ℝ, 0 < t ∧ p = o + t • v :=
  mem_filter

/-- A centre with equal occupancy on every pair of opposite open rays. -/
structure Balanced (P : Finset ℂ) (o : ℂ) : Prop where
  mem : o ∈ P
  opposite : ∀ v : ℂ, v ≠ 0 → (rayPts P o v).card = (rayPts P o (-v)).card

end Directions.Critical

namespace Directions

/-- The odd case of equality in the real direction bound. -/
structure Critical (P : Finset ℂ) : Prop where
  noncol : ¬Collinear ℝ (P : Set ℂ)
  odd : Odd P.card
  count : (lines P).card ≤ P.card - 1

end Directions
