/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionMass

public import Lift30.Background.Results.JamisonPartners

/-!
# Crossing triangles witnessed in a bounded time interval
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring

variable {P : Finset ℂ} {x y : ℂ} {i j k a : ℤ} {L b : ℕ}

def TriSite (P : Finset ℂ) (L : ℕ) (j a : ℤ) :=
  ∃ i k z : ℤ, Swap P j i k ∧ rank P j i = a ∧ rank P j k = a+1 ∧
    ∃ l r : ℤ, |l-j| ≤ L ∧ |r-j| ≤ L ∧ Swap P l i z ∧ Swap P r k z

def triSites (P : Finset ℂ) (L : ℕ) :=
  (box P).filter fun w => TriSite P L w.1 w.2

end Directions.BandGap.Lift.Rank.Projection

