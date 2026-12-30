/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingRows
public import Lift30.Flows.DrawingBalanced

/-!
# From counterexamples to a stationary population of straight trajectories
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average Paths
namespace Drawing

open Projection
variable {B : ℝ}

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}


theorem Weak.paired (e : Weak h φ ν) : ∀ᵐ x ∂(ν : Measure (State B)), Paired x := by
  filter_upwards [e.samples] with x hx
  apply closure_minimal _ paired_closed hx
  rintro _ ⟨S,w,_,rfl⟩
  exact S.balanced w

def NoRows : Prop :=
  ∀ (B : ℝ) (μ : Measure (State B)) [IsFiniteMeasure μ] [NeZero μ]
    (F : State B → Profile), LimitRows μ F → False

end Drawing

end Directions.BandGap.Lift.Rank

