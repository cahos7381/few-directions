/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildChart
public import Frontier.Flows.WildSelect

/-!
# Almost every sampled board has the required recurrence and drift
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

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Weak.horiz_law (e : Weak h φ ν) :
    MarkLaw (ν : Measure (State B)) (system B).grid horiz := by
  refine ⟨fun i => (continuous_horiz i).measurable,fun j i =>
    (measurable_of_countable fun z : ℤ => (z:ℝ)).comp (e.stationary.ranks j i),?_⟩
  intro k
  refine ⟨_,e.stationary.space k,Eventually.of_forall fun x i => ?_⟩
  refine ⟨rfl,fun j => ?_⟩
  change (system B).rank _ _ _ = _ + (system B).rank _ _ _
  rw [(system B).spatial,add_comm k i,add_sub_cancel]

theorem Weak.single (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), (system B).Single x := by
  have hm : Large P (fun _ _ _ => True) := by intro L q; simp
  filter_upwards [e.select hm] with x hx
  obtain ⟨p,w,hh,_⟩ := hx
  exact hh.single

theorem Weak.typical (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Typical x := by
  have hs := e.stationary
  have hi := e.integrable_step
  filter_upwards [hs.drifts hi,hs.separated e.single hi,hs.windows hi,e.horiz_law.windows]
    with x hd he hw hx
  exact ⟨hd,he,hw,hx _ hd⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
