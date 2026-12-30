/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseWeak
public import Frontier.Windows.DiffuseTotal

/-!
# A purely atomic law with genuine one-sided and centered frequencies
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
variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Weak.finite_speeds (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) →
      (system B).FiniteSpeeds x := by
  filter_upwards [e.diffuse hl,e.stationary.finite_speeds] with x hd ht hn
  exact ht (hd hn)

theorem Weak.atomic (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) →
      (system B).Atomic x := by
  filter_upwards [e.diffuse hl,e.stationary.atomic] with x hd ht hn
  exact ht (hd hn)

end Drawing

end Directions.BandGap.Lift.Rank.Wild
