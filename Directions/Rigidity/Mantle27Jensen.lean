module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poisson–Jensen inequality specialized to a holomorphic determinant
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Complex Real MeromorphicOn
open scoped ComplexConjugate

variable {c z w : ℂ} {R : ℝ} {g : ℂ → ℂ}

theorem factor_gap (R : ℝ) (z w : ℂ) :
    ‖(R:ℂ)^2 - conj z * w‖^2 - ‖(R:ℂ)*(w-z)‖^2 =
      (R^2-‖z‖^2)*(R^2-‖w‖^2) := by
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem factor_log_nonneg (hz : ‖z‖ < R) (hw : ‖w‖ < R) :
    0 ≤ Real.log ‖canonicalFactor R z w‖ := by
  by_cases h : w = z
  · simp [h]
  have hR : 0 < R := (norm_nonneg _).trans_lt hz
  have h₀ : 0 < ‖(R:ℂ)*(w-z)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr h))
  have h₁ : 0 < R^2 - ‖z‖^2 := sub_pos.mpr (by gcongr)
  have h₂ : 0 < R^2 - ‖w‖^2 := sub_pos.mpr (by gcongr)
  have h₃ := mul_pos h₁ h₂
  rw [← factor_gap] at h₃
  apply Real.log_nonneg
  rw [canonicalFactor_apply,norm_div]
  exact (one_le_div h₀).mpr (le_of_sq_le_sq (sub_pos.mp h₃).le (norm_nonneg _))

theorem jensen_point (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hw : w ∈ ball c R) (hn : g w ≠ 0) :
    Real.log ‖g w‖ ≤ circleAverage (poissonKernel c w •
      (fun z => Real.log ‖g z‖)) c R := by
  have ha := hg w (ball_subset_closedBall hw)
  have ho := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn
  have he := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt hw ho hg.meromorphicOn
  rw [ha.meromorphicTrailingCoeffAt_of_ne_zero hn] at he
  rw [he]
  apply sub_le_self
  apply finsum_nonneg
  intro i
  have hi : 0 ≤ divisor g (ball c R) i :=
    (hg.mono ball_subset_closedBall).divisor_nonneg i
  by_cases hz : i ∈ ball c R
  · exact mul_nonneg (by exact_mod_cast hi)
      (factor_log_nonneg (mem_ball_iff_norm.mp hz) (mem_ball_iff_norm.mp hw))
  simp [hz]

theorem poisson_bounds (hz : z ∈ sphere c R) (hw : ‖w-c‖ ≤ R/2) (hr : 0 < R) :
    0 ≤ poissonKernel c w z ∧ poissonKernel c w z ≤ 4 := by
  have h₁ := mem_sphere_iff_norm.mp hz
  have h₂ : R/2 ≤ ‖z-c-(w-c)‖ := by
    have h := abs_norm_sub_norm_le (z-c) (w-c)
    exact (show R/2 ≤ ‖z-c‖-‖w-c‖ by linarith).trans ((le_abs_self _).trans h)
  rw [poissonKernel_def,h₁]
  constructor
  · exact div_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (w-c)])) (sq_nonneg _)
  rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le (by positivity) h₂))]
  nlinarith [sq_nonneg ‖w-c‖]

theorem poisson_center (hz : z ∈ sphere c R) (hr : 0 < R) :
    Tendsto (fun w => poissonKernel c w z) (𝓝 c) (𝓝 1) := by
  have h₁ := mem_sphere_iff_norm.mp hz
  have hh : ContinuousAt (fun w => poissonKernel c w z) c := by
    simp only [poissonKernel_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [h₁,hr.ne'])
  simpa [poissonKernel_def,h₁,hr.ne'] using hh.tendsto

end Directions.Mantle
