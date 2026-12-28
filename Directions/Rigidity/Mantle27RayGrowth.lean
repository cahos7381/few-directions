module

public import Directions.Rigidity.Mantle27Universal

/-!
# Logarithmic growth of the normalized angular factor
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real Metric
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {χ : Measure ℝ} [IsFiniteMeasure χ]
  {s h B K x t : ℝ} {p q z : ℂ} {A D : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

theorem log_vertical_bound (a : ℝ) (hh : 0 < h) :
    |log ‖liftZ a h‖ - log ‖liftZ a 1‖| ≤ |log h| := by
  have hu : 0 < ‖liftZ a 1‖ := zero_lt_one.trans_le (unit_height_lb _)
  have hv : 0 < ‖liftZ a h‖ := norm_pos_iff.mpr (by
    intro e
    exact liftZ_nonreal a hh (congrArg Complex.im e))
  rcases le_total h 1 with h'|h'
  · have h₂ := (sq_le_sq₀ hh.le zero_le_one).mpr h'
    have h₁ : ‖liftZ a h‖ ≤ ‖liftZ a 1‖ := by
      rw [← sq_le_sq₀ hv.le hu.le,norm_liftZ_sq,norm_liftZ_sq]
      exact add_le_add le_rfl h₂
    have h₃ : h * ‖liftZ a 1‖ ≤ ‖liftZ a h‖ := by
      rw [← sq_le_sq₀ (mul_pos hh hu).le hv.le,mul_pow,norm_liftZ_sq,norm_liftZ_sq]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg a)]
    have h₄ := log_le_log (mul_pos hh hu) h₃
    rw [log_mul hh.ne' hu.ne'] at h₄
    rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log hv h₁)),abs_of_nonpos (log_nonpos hh.le h')]
    linarith only [h₄]
  have h₂ := (sq_le_sq₀ zero_le_one hh.le).mpr h'
  have h₁ : ‖liftZ a 1‖ ≤ ‖liftZ a h‖ := by
    rw [← sq_le_sq₀ hu.le hv.le,norm_liftZ_sq,norm_liftZ_sq]
    exact add_le_add le_rfl h₂
  have h₃ : ‖liftZ a h‖ ≤ h * ‖liftZ a 1‖ := by
    rw [← sq_le_sq₀ hv.le (mul_pos hh hu).le,mul_pow,norm_liftZ_sq,norm_liftZ_sq]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg a)]
  have h₄ := log_le_log hv h₃
  rw [log_mul hh.ne' hu.ne'] at h₄
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hu h₁)),abs_of_nonneg (log_nonneg h')]
  linarith only [h₄]

theorem rayLog_growth (s d : ℝ) (hh : 0 < h) : |rayLog s h d| ≤ |log h| + |s| := by
  apply (abs_sub_le _ (log ‖liftZ (s-d) 1‖) _).trans
  refine add_le_add (log_vertical_bound _ hh) ((rayLog_unit s d).trans ?_)
  simpa using log_le_sub_one_of_pos (show 0 < 1 + |s| by positivity)

theorem light_one (z : ℂ) : 1 ≤ light z := le_add_of_nonneg_right (abs_nonneg _)

theorem rayLog_light (d : ℝ) (hz : z.im ≠ 0) (hk : |z.re| ≤ K) :
    |rayLog z.re |z.im| d| ≤ (1+K)*light z := by
  apply (rayLog_growth _ _ (abs_pos.mpr hz)).trans
  rw [add_mul,one_mul]
  exact add_le_add (le_add_of_nonneg_left zero_le_one)
    (hk.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hk) (light_one z)))

theorem rayPotential_light (χ : Measure ℝ) [IsFiniteMeasure χ] (hz : z.im ≠ 0)
    (hk : |z.re| ≤ K) :
    |rayPotential χ z.re (|z.im|)| ≤ (1+K)*light z * χ.real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun d =>
    (Real.norm_eq_abs _).trans_le (rayLog_light d hz hk))

theorem logDistance_light (p q : ℂ) (hz : z.im ≠ 0) (hk : |z.re| ≤ K) :
    ‖logDistance (project (liftZ z.re |z.im|)) p q -
      logDistance (project Complex.I) p q‖ ≤ (1+K)*light z := by
  have hn : 0 ≤ (1+K)*light z := mul_nonneg
    (add_nonneg zero_le_one ((abs_nonneg _).trans hk)) (zero_le_one.trans (light_one z))
  by_cases he : p = q
  · simpa [he,logDistance] using hn
  have hb : logDistance (project Complex.I) p q = logDistance id p q := by
    simp only [logDistance,id_eq,base_projection,← mul_sub,norm_mul,Complex.norm_I,one_mul]
  rw [chart_log ((Plex.injective (liftZ_nonreal z.re (abs_pos.mpr hz))).ne he),hb,
    add_sub_cancel_left,Real.norm_eq_abs,eyeKernel]
  split
  · rwa [abs_zero]
  exact rayLog_light _ hz hk

end Directions.Mantle
