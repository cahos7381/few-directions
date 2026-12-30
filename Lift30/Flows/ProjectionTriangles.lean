/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionMates

/-!
# Relating an oriented edge to its adjacent exchange
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring

variable {P : Finset ℂ} {x y : ℂ}

def seat (P : Finset ℂ) (x : ℂ) : ℤ := spot P (first P) x

theorem swap_seats (h : Clean P) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (hv : valid P (index P x y)) :
    Swap P (index P x y) (seat P x) (seat P y) := by
  have he : seat P x ≠ seat P y := (h.place_inj _).ne hx hy hn
  have hh := swap_index_of_valid h (place_live h _ hx) (place_live h _ hy) he
  unfold seat at *
  rw [point_place h hx,point_place h hy] at hh
  exact hh hv

end Directions.BandGap.Lift.Rank.Projection
