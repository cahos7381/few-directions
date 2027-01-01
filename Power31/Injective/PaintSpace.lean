/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintTime

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

open _root_.Lift30
namespace Bands
namespace Kit
variable {L : ℝ} {D : Kit x L}
attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

namespace Run
variable (R : Run F y)

theorem cut_lipschitz (a b : ℝ) : |Score.cut a-Score.cut b| ≤ 2*|a-b| := by
  unfold Score.cut
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left,←mul_sub,abs_mul,abs_sub_comm |b|,abs_of_pos (two_pos : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num)

abbrev cursor (m : ℕ) (i : ℤ) := current x (R.t m) (R.index m i) / F.size (R.s m)

theorem rank_error (i : ℤ) : Tendsto (fun m => R.cursor m i - (R.b m:ℝ)/F.size (R.s m))
    atTop (𝓝 0) := by
  have ht : Tendsto (fun m => R.cursor m i - ((R.b m+i:ℤ):ℝ)/F.size (R.s m))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [R.window R.b R.places i,(F.grows.comp R.grows).eventually
      (D.drawn.uniform 6 (show 0 < ε/2 by positivity))] with m hm hu
    have hj : |(R.t m:ℝ)| ≤ 6*F.size (R.s m) :=
      (in_span.mp (R.times m)).trans (by linarith [F.size_pos (R.s m)])
    have hr : (system B).rank x (R.t m) (R.index m i) = R.b m+i := rank_source ..
    have ha := hu _ hj (R.index m i) (.inl (by rwa [hr]))
    rw [hr] at ha
    rw [Real.dist_eq,sub_zero,cursor,←sub_div,abs_div,abs_of_pos (F.size_pos _),
      div_lt_iff₀ (F.size_pos _),abs_sub_comm]
    exact ha.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (F.size_pos _))
  have hh := ht.add ((F.size_grows.comp R.grows).const_div_atTop (i:ℝ))
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards with m
  simp only [comp_apply,Int.cast_add]
  ring

theorem mask_limit (i : ℤ) :
    Tendsto (fun m => Score.cut (R.cursor m i)) atTop (𝓝 (hue y (0,i) 2)) := by
  apply (R.reading 0 i 2).congr'
  filter_upwards with m
  rw [add_zero,paint_mask]
  rfl

include R
theorem fixed_mask (i : ℤ) : hue y (0,i) 2 = hue y 0 2 := by
  have ht := (R.rank_error i).sub (R.rank_error 0)
  simp only [sub_sub_sub_cancel_right,sub_zero] at ht
  have hh := (tendsto_const_nhds (x:=(2:ℝ))).mul ht.abs
  rw [abs_zero,mul_zero] at hh
  have he : Tendsto (fun m => Score.cut (R.cursor m i) - Score.cut (R.cursor m 0))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => cut_lipschitz ..) hh
  exact sub_eq_zero.mp (tendsto_nhds_unique ((R.mask_limit i).sub (R.mask_limit 0)) he)

theorem fixed_dir (i : ℤ) : hue y (0,i) 5 = hue y 0 5 := by
  have ht := R.reading 0 i 5
  have hh := R.reading 0 0 5
  simp only [paint_direction] at ht hh
  exact tendsto_nhds_unique ht hh

end Run

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
