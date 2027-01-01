/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkWave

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

theorem wave_avg (L : ℝ) (x : State B) (n : ℕ) :
    |(system B).space.avg (wave L) n x| ≤ (system B).space.avg (mass L) n x := by
  rw [Axis.avg,Axis.avg,abs_mul,abs_of_pos (show (0:ℝ)<(2*n+1:ℝ)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun _ _ => wave_control ..))) (by positivity)

theorem centered_eq {a b : ℝ} (ha : |a| ≤ b) : a - Score.trim (a/b)*b = 0 := by
  by_cases hb : b = 0
  · rw [hb] at ha
    rw [hb,mul_zero,sub_zero]
    exact abs_nonpos_iff.mp ha
  have hp : 0 < b := lt_of_le_of_ne ((abs_nonneg a).trans ha) (Ne.symm hb)
  have he : |a/b| ≤ 1 := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr ha
  rw [Score.trim_eq he,div_mul_cancel₀ _ hb,sub_self]

theorem signal_avg (h : (system B).Stationary μ) (L : ℝ) (x : State B) (n : ℕ) :
    (system B).space.avg (signal L) n x = (system B).space.avg (wave L) n x -
      center L x * (system B).space.avg (mass L) n x := by
  simp only [Axis.avg,signal,center_space h,sum_sub_distrib,←mul_sum]
  ring

def Quiet (L : ℝ) (x : State B) :=
  Tendsto (fun n => (system B).space.avg (signal L) n x) atTop (𝓝 0)

theorem quiet [IsFiniteMeasure μ] (h : (system B).Stationary μ) (L : ℝ) :
    ∀ᵐ x ∂μ, Quiet L x := by
  have hw := wave_fixed h L
  have hm := mass_fixed h L
  filter_upwards [h.space.limit hw.meas hw.bound,h.space.limit hm.meas hm.bound]
    with x h₁ h₂
  have he := le_of_tendsto_of_tendsto' h₁.abs h₂ (wave_avg L x)
  have ht := h₁.sub ((tendsto_const_nhds (x:=center L x)).mul h₂)
  erw [show _ - center L x * _ = 0 from centered_eq he] at ht
  exact ht.congr' (Eventually.of_forall fun n => (signal_avg h L x n).symm)

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
