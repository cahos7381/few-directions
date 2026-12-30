/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseReads
public import Frontier.Flows.WildTypical

/-!
# Repeated velocities force purely atomic velocity rows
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

theorem Weak.ray_plots (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), (system B).HasRayPlots x := by
  unfold Flow.HasRayPlots
  apply ae_all_iff.mpr
  intro C
  filter_upwards [e.select ((hl.rare_tests C).large h),
    e.stationary.drifts e.integrable_step] with x hs hd N
  obtain ⟨p,w,hr,_,hw⟩ := hs
  exact hr.plot (C:=C) hd (fun n => (hw n).2) N

/-- No hypothesis on the number of velocity classes, their geometry,
or the distance of the hidden directions. -/
theorem Weak.diffuse (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) →
      ∀ i, ¬(system B).Sparse x i :=
  e.stationary.diffuse e.integrable_step e.single (e.ray_plots hl)

end Drawing

end Directions.BandGap.Lift.Rank.Wild
