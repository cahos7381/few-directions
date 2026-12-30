module

public import Addenda.Limits.BandGapTracePolarInverse

/-!
# Entire approximation of all inverse slices in one fixed square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


theorem square_approx_of_disk (hg : ∀ z ∈ closedBall (0:ℂ) 10, AnalyticAt ℂ h z) :
    squareApprox h := by
  have hd : DifferentiableOn ℂ h (closedBall (0:ℂ) ((10 : NNReal):ℝ)) := by
    norm_num
    exact fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have ht := (hd.hasFPowerSeriesOnBall (by norm_num)).tendstoUniformlyOn
    (show ((9 : NNReal) : ℝ≥0∞) < ((10 : NNReal) : ℝ≥0∞) by norm_num)
  intro δ hδ
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ht _ hδ).exists
  refine ⟨_,partial_sum_entire (cauchyPowerSeries h 0 ((10 : NNReal):ℝ)) n,fun z hz => ?_⟩
  have hm : z ∈ Metric.ball (0:ℂ) ((9 : NNReal):ℝ) := by
    rw [mem_ball,dist_zero_right]
    norm_num
    exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith only [hz.1,hz.2])
  simpa only [zero_add,dist_eq_norm,norm_sub_rev (h z)] using hn z hm

theorem vertical_slice_approx (hρ : 0 < ρ)
    (hh : ∀ z ∈ Metric.ball (a,c) (11*ρ), AnalyticAt ℂ φ z ∧ ‖φ z‖ ≤ H)
    (ht : t < 11*ρ) (hw : w ∈ Metric.ball c t) :
    squareApprox (fun z => -φ (a+ρ*z,w)) ∧ ∀ z ∈ Q 4, ‖-φ (a+ρ*z,w)‖ ≤ H := by
  have hu (z : ℂ) (hz : ‖z‖ ≤ 10) : (a+ρ*z,w) ∈ Metric.ball (a,c) (11*ρ) := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,(Metric.mem_ball.mp hw).trans ht⟩
    change dist (a+ρ*z) a < 11*ρ
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left hz hρ.le).trans_lt (by linarith only [hρ])
  constructor
  · apply square_approx_of_disk
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have he : AnalyticAt ℂ (fun v : ℂ => (a+ρ*v,w)) z :=
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).prod analyticAt_const
    exact ((hh _ (hu z hz)).1.comp (f := fun v : ℂ => (a+ρ*v,w)) (x := z) he).neg
  intro z hz
  rw [norm_neg]
  exact (hh _ (hu z ((Complex.norm_le_abs_re_add_abs_im z).trans
    (by linarith only [hz.1,hz.2])))).2

end BandGap

end Directions
