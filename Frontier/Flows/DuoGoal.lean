/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoPatch

/-!
# The two-velocity covering property
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
def Duos (x : State B) : Prop :=
  ∀ C q : ℕ, ∃ k H : ℕ, 0 < k ∧ ∀ t : ℕ, ∀ᶠ T in atTop,
    ∀ {S : ℕ → Sheet B} {w : ℕ → Tail.Window}, Reads x S w →
    ∀ᶠ n in atTop, q*((system B).skipped x (bead S w n) (S n).points ((C+1)*T) T H k t).card < T^2

end Drawing

end Directions.BandGap.Lift.Rank.Wild
