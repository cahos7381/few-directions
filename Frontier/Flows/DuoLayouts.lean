/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoAlternative

/-!
# Two-velocity layouts in every deep finite readback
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
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}
  {x : State B}

theorem duos (hx : Typical x) (hs : (system B).Single x) (hw : (system B).Settled x)
    (hn : ¬(system B).Three x) : Duos x := by
  intro C q
  obtain ⟨k,H,hk,hu⟩ := Flow.duo_alternative hx.moves hs hx.separates hw hn C q
  refine ⟨k,H,hk,?_⟩
  intro t
  filter_upwards [hu t] with T hT S w hr
  filter_upwards [hr.bare hx.moves ((C+1)*T),hr.faithful hx.moves ((C+1)*T),
    hr.rank_span ((C+1)*T)] with n hn hf hi
  obtain ⟨D,G,hp⟩ := hn
  obtain ⟨α,hi,hs⟩ := hi
  exact hT hp hf (S n).regular.sep hi hs

theorem Weak.duos (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬(system B).Three x → Duos x := by
  filter_upwards [e.typical,e.single,e.stationary.settled e.integrable_step] with x ht hs hw
  exact Drawing.duos ht hs hw

end Drawing

end Directions.BandGap.Lift.Rank.Wild
