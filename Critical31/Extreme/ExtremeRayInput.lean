/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.IndexedSpokes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- All exterior points in a half-turn are in the row through the
next first point parallel to the initial ray. -/
def IndexedSpokes.ParallelRow (C : IndexedSpokes) (i : ℤ) : Prop :=
  ∀ j : ℤ, i < j → j < i+C.s → ∀ a ∈ C.A j,
    det (C.p i) (a • C.p j) = det (C.p i) (C.p (i+1))

end Directions.Critical
