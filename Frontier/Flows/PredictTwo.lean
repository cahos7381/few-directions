/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.PredictNecessity
public import Frontier.Flows.DuoLayouts

/-!
# An unconditional two-speed transfer to witnesses with diverging hidden index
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
open Projection (spot)
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

variable {D : ℕ}

theorem Weak.two_to_hinges (e : Weak h φ ν) (hl : SlowLines P D) (ht : ThinTraces P)
    (hp : ∃ᵐ x ∂(ν : Measure (State B)), ¬(system B).Three x ∧ ¬OneSpeed x) :
    ManyHinges P := by
  apply e.many_hinges hl ht
  exact (hp.and_eventually e.duos).mono fun _ hy => ⟨hy.2 hy.1.1,hy.1⟩

theorem Weak.one_or_three (e : Weak h φ ν) (hl : SlowLines P D) (ht : ThinTraces P)
    (hh : ThinHinges P) :
    ∀ᵐ x ∂(ν : Measure (State B)), OneSpeed x ∨ (system B).Three x := by
  filter_upwards [e.exclude_two hl ht hh,e.duos] with x he hd
  exact or_iff_not_imp_right.mpr fun h₂ => he (hd h₂) h₂

theorem Weak.two_windows (e : Weak h φ ν) (ht : ThinTraces P) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬(system B).Three x → DuoWindows h x := by
  filter_upwards [e.duo_windows ht,e.duos] with x hw hd
  exact hw ∘ hd

end Drawing

end Directions.BandGap.Lift.Rank.Wild
