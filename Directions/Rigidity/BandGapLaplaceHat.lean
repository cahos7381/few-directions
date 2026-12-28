module

public import Directions.Rigidity.Mantle27SoftBasic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The unit disk area and support of the radial Laplacian profile
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}


variable {S T : Set ℂ} {t u : ℝ}


def diskArea := volume.real (Metric.ball (0 : ℂ) 1)

theorem disk_area_pos : 0 < diskArea := by
  exact ENNReal.toReal_pos (measure_ball_pos volume (0:ℂ) one_pos).ne'
    (measure_ball_lt_top.ne)

def lapHat (r : ℝ) (y z : ℂ) := max (1 - ‖z-y‖^2/r^2) 0

theorem hat_nonneg (r : ℝ) (y z : ℂ) : 0 ≤ lapHat r y z := le_max_right _ _

theorem hat_le_one (r : ℝ) (y z : ℂ) : lapHat r y z ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one

theorem hat_zero (hr : 0 < r) (h : z ∉ Metric.ball y r) :
    lapHat r y z = 0 := by
  rw [mem_ball,dist_eq_norm,not_lt] at h
  have hu : 1 ≤ ‖z-y‖^2/r^2 := (one_le_div (sq_pos_of_pos hr)).mpr
    (pow_le_pow_left₀ hr.le h _)
  exact max_eq_right (sub_nonpos.mpr hu)

theorem hat_integrable (hr : 0 < r) (y : ℂ) : Integrable (lapHat r y) := by
  have hc : Continuous (lapHat r y) := by unfold lapHat; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r)
  intro z hz
  by_contra h
  exact hz (hat_zero hr (fun h₀ => h (ball_subset_closedBall h₀)))

end BandGap

end Directions
