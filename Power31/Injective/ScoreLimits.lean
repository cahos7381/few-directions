/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ScoreStrict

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
namespace Score

variable {L m t c d : ℝ} {π : ProbabilityMeasure MacroPoint} {p : MacroPoint}

theorem squash_top : Tendsto squash atTop (𝓝 1) := by
  have h₁ : Tendsto (fun c : ℝ => 1+c) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp h₁)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with c hc
  change 1-(1+c)⁻¹ = squash c
  rw [squash,abs_of_pos hc]
  field_simp
  ring

theorem squash_bot : Tendsto squash atBot (𝓝 (-1)) := by
  apply (squash_top.neg.comp tendsto_neg_atBot_atTop).congr'
  filter_upwards with c
  change -(squash (-c)) = squash c
  rw [squash,squash,abs_neg,neg_div,neg_neg]

theorem residue_top (a z : ℝ) :
    Tendsto (residue a z) atTop (𝓝 (-|a|)) := by
  change Tendsto (fun c => a*squash (z-c*a)) atTop _
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have h : Tendsto (fun c => z-c*a) atTop atTop := by
      simp_rw [sub_eq_add_neg,←mul_neg,mul_comm _ (-a)]
      exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (neg_pos.mpr ha))
    simpa only [comp_apply,abs_of_neg ha,neg_neg,mul_one] using
      (tendsto_const_nhds (x:=a)).mul (squash_top.comp h)
  · simp [ha]
  have h : Tendsto (fun c => z-c*a) atTop atBot := by
    simp_rw [sub_eq_add_neg,←mul_neg,mul_comm _ (-a)]
    exact tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  simpa only [comp_apply,abs_of_pos ha,mul_neg_one] using
    (tendsto_const_nhds (x:=a)).mul (squash_bot.comp h)

theorem residue_neg_top (a z : ℝ) :
    Tendsto (fun c => residue a z (-c)) atTop (𝓝 |a|) := by
  have he := (residue_top (-a) z).neg
  rw [neg_neg,abs_neg] at he
  apply he.congr'
  filter_upwards with c
  rw [residue,residue,mul_neg,neg_mul,neg_mul,neg_neg]

theorem net_top (L m t : ℝ) (π : ProbabilityMeasure MacroPoint) :
    Tendsto (net L m π t) atTop (𝓝 (-(∫ p, bulk L m t p ∂(π:Measure MacroPoint)))) := by
  rw [←integral_neg]
  apply tendsto_integral_filter_of_dominated_convergence (F:=fun c => test L m t c)
    (fun _ => 1+|m|) (Eventually.of_forall fun _ => (test_cont ..).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact test_bound ..) (integrable_const _)
  filter_upwards with p
  unfold bulk
  rw [←mul_neg]
  exact tendsto_const_nhds.mul (residue_top _ _)

theorem net_neg_top (L m t : ℝ) (π : ProbabilityMeasure MacroPoint) :
    Tendsto (fun c => net L m π t (-c)) atTop
      (𝓝 (∫ p, bulk L m t p ∂(π:Measure MacroPoint))) := by
  apply tendsto_integral_filter_of_dominated_convergence (F:=fun c => test L m t (-c))
    (fun _ => 1+|m|) (Eventually.of_forall fun _ => (test_cont ..).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact test_bound ..) (integrable_const _)
  filter_upwards with p
  exact tendsto_const_nhds.mul (residue_neg_top _ _)

end Score
end Drawing
end Directions.BandGap.Lift.Rank.Wild
