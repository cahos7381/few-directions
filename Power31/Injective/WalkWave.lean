/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkMean

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Walking

variable {L M : ℝ}

def mass (L : ℝ) (x : State B) := if |velocity x 0| < L then (1:ℝ) else 0
def wave (L : ℝ) (x : State B) := if |velocity x 0| < L then velocity x 0 / L else 0

theorem mass_fixed (h : (system B).Stationary μ) (L : ℝ) :
    Fixed (system B) (mass L) := by
  constructor
  · exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp (velocity_measurable h 0)) measurable_const)
      measurable_const measurable_const
  · intro y
    unfold mass
    split <;> norm_num
  intro t y
  have he : velocity ((system B).follow.move t y) 0 = velocity y 0 := by
    simpa only [Flow.follow,sub_self] using velocity_root y t ((system B).rank y t 0) 0
  rw [mass,mass,he]

theorem wave_control (L : ℝ) (x : State B) : |wave L x| ≤ mass L x := by
  unfold wave mass
  split
  · rename_i h
    have hp := (abs_nonneg _).trans_lt h
    rw [abs_div,abs_of_pos hp]
    exact (div_lt_one hp).mpr h |>.le
  simp

theorem wave_fixed (h : (system B).Stationary μ) (L : ℝ) :
    Fixed (system B) (wave L) := by
  constructor
  · exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp (velocity_measurable h 0)) measurable_const)
      ((velocity_measurable h _).div_const _) measurable_const
  · exact fun y => (wave_control L y).trans
      ((le_abs_self _).trans ((mass_fixed h L).bound y))
  intro t y
  have he : velocity ((system B).follow.move t y) 0 = velocity y 0 := by
    simpa only [Flow.follow,sub_self] using velocity_root y t ((system B).rank y t 0) 0
  rw [wave,wave,he]

def center (L : ℝ) (x : State B) :=
  Score.trim (mean (system B) (wave L) x / mean (system B) (mass L) x)

def signal (L : ℝ) (x : State B) := wave L x - center L x * mass L x

theorem center_bound (L : ℝ) (x : State B) : |center L x| ≤ 1 := Score.trim_bound _

theorem signal_bound (L : ℝ) (x : State B) : |signal L x| ≤ 2 := by
  have hm : mass L x ≤ 1 := by unfold mass; split <;> norm_num
  have hn := (abs_nonneg _).trans (wave_control L x)
  have hh := abs_sub (wave L x) (center L x * mass L x)
  rw [abs_mul,abs_of_nonneg hn] at hh
  unfold signal
  linarith only [hh,wave_control L x,hm,mul_le_of_le_one_left hn (center_bound L x)]

theorem center_measurable (h : (system B).Stationary μ) (L : ℝ) :
    Measurable (center (B:=B) L) :=
  Score.trim_cont.measurable.comp
    (((wave_fixed h L).measurable h).div ((mass_fixed h L).measurable h))

theorem signal_measurable (h : (system B).Stationary μ) (L : ℝ) :
    Measurable (signal (B:=B) L) :=
  (wave_fixed h L).meas.sub ((center_measurable h L).mul (mass_fixed h L).meas)

theorem center_space (h : (system B).Stationary μ) (L : ℝ) (x : State B) (i : ℤ) :
    center L ((system B).space.move i x) = center L x := by
  rw [center,center,(wave_fixed h L).same,(mass_fixed h L).same]

theorem signal_value (h : (system B).Stationary μ) (L : ℝ) (x : State B) (i : ℤ) :
    signal L ((system B).space.move i x) =
    if |velocity x i| < L then velocity x i/L - center L x else 0 := by
  rw [signal,wave,mass,center_space h,velocity_space,zero_add]
  split <;> simp

theorem centered [IsFiniteMeasure μ] (h : (system B).Stationary μ) (L : ℝ) :
    ∀ᵐ x ∂μ, ∀ t i, center L ((system B).root x t i) = center L x := by
  filter_upwards [(wave_fixed h L).all h,(mass_fixed h L).all h] with x h₁ h₂ t i
  rw [center,center,h₁,h₂]

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
