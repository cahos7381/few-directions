module

public import Directions.Reduction.JamisonHankelWindow
public import Directions.Reduction.JamisonCubicGrowth
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Holomorphic logarithms of bounded fields on the disk
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}
variable {f : ℂ → ℂ}


structure Bounded (μ : Measure ℂ) (f : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound : ∀ᵐ x ∂μ, ‖f x‖≤1

def profile (μ : Measure ℂ) (f : ℂ → ℂ) (w : ℂ) :=
  ∫ x, Complex.log (1+w*f x) ∂μ

def resolvent (μ : Measure ℂ) (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :=
  ∫ x, f x ^ n / (1+w*f x) ∂μ

theorem slit (hw : ‖w‖<1) (hz : ‖z‖≤1) : 1+w*z∈slitPlane := by
  rw [mem_slitPlane_iff,add_re,one_re]
  have ht := abs_re_le_norm (w*z)
  rw [norm_mul] at ht
  exact Or.inl (by linarith only [hw,abs_le.mp ht,mul_le_of_le_one_right (norm_nonneg w) hz])

theorem away (hw : ‖w‖≤r) (hz : ‖z‖≤1) : 1-r ≤ ‖1+w*z‖ := by
  have ht := norm_sub_norm_le (1:ℂ) (-(w*z))
  rw [norm_one,norm_neg,norm_mul,sub_neg_eq_add] at ht
  exact le_trans (sub_le_sub_left ((mul_le_of_le_one_right (norm_nonneg w) hz).trans hw) 1) ht

theorem denominator (hw : ‖w‖<1) (hz : ‖z‖≤1) : 1+w*z≠0 :=
  norm_pos_iff.mp ((sub_pos.mpr hw).trans_le (away le_rfl hz))

theorem rational_bound (hw : ‖w‖≤r) (hr : r<1) (hz : ‖z‖≤1) (n : ℕ) :
    ‖z^n/(1+w*z)‖ ≤ 1/(1-r) := by
  rw [norm_div,norm_pow]
  exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) hz) (sub_pos.mpr hr) (away hw hz)

theorem Bounded.rational (hf : Bounded μ f) (w : ℂ) (n : ℕ) :
    Measurable (fun x => f x ^ n / (1+w*f x)) :=
  (hf.meas.pow_const n).div (measurable_const.add (measurable_const.mul hf.meas))

theorem Bounded.log_meas (hf : Bounded μ f) (w : ℂ) :
    Measurable (fun x => Complex.log (1+w*f x)) :=
  Complex.measurable_log.comp (measurable_const.add (measurable_const.mul hf.meas))

variable [IsFiniteMeasure μ]

theorem Bounded.log_int (hf : Bounded μ f) (hw : ‖w‖<1) :
    Integrable (fun x => Complex.log (1+w*f x)) μ := by
  have hc : ContinuousOn (fun z => Complex.log (1+w*z)) (Metric.closedBall 0 1) := by
    apply (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.clog
    exact fun z hz => slit hw (by simpa using hz)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc
  refine (integrable_const K).mono' (hf.log_meas _).aestronglyMeasurable ?_
  exact hf.bound.mono fun x hx => hK (f x) (by simpa using hx)

theorem Bounded.rational_int (hf : Bounded μ f) (hw : ‖w‖<1) (n : ℕ) :
    Integrable (fun x => f x ^ n / (1+w*f x)) μ :=
  (integrable_const _).mono' (hf.rational w n).aestronglyMeasurable
    (hf.bound.mono fun _ hx => rational_bound le_rfl hw hx n)

end HarmonicView

end Directions
