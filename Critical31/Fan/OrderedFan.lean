/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRadii
public import Directions.Occupancy.Coordinates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- Occupied open rays, indexed in positive angular order around the centre.
The index increases by s in a half-turn. -/
structure OrderedFan (P : Finset ℂ) where
  s : ℕ
  e : ℤ → ℂ
  two : 2 ≤ s
  ne : ∀ i : ℤ, e i ≠ 0
  turn : ∀ i : ℤ, e (i+s) = -e i
  order : ∀ i j : ℤ, i < j → j < i+s → 0 < det (e i) (e j)
  live : ∀ i : ℤ, (radii P (e i)).Nonempty
  cover : ∀ z ∈ P, z ≠ 0 → ∃ i : ℤ, ∃ a ∈ radii P (e i), z = a • e i
  count : P.card = 2 * (∑ i ∈ range s, (radii P (e i)).card) + 1

end Directions.Critical
