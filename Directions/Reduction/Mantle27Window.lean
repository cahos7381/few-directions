module

public import Directions.Reduction.Mantle27Profile

/-!
# Exact logarithm integral for a reciprocal shift
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Uniform parameter for the reciprocal shift. Its total mass is two. -/
abbrev window : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)

theorem avoid_singleton (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  rw [ae_iff]
  simp

theorem window_avoid (a : ℝ) : ∀ᵐ t ∂window, t ≠ a :=
  ae_restrict_of_ae (avoid_singleton a)

theorem window_integral (f : ℝ → ℝ) :
    (∫ s, f s ∂window) = ∫ s in (-1:ℝ)..1, f s := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

theorem window_log (z : ℝ) : Integrable (fun s => Real.log (s+z)) window := by
  have h : IntervalIntegrable Real.log volume (-1+z) (1+z) :=
    intervalIntegral.intervalIntegrable_log'
  have hh := h.comp_add_right z
  rw [add_sub_cancel_right,add_sub_cancel_right] at hh
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hh

theorem window_log_difference (z : ℝ) :
    (∫ s, Real.log (s+z) - Real.log s ∂window) = logJump z := by
  have h : Integrable Real.log window := by simpa using window_log 0
  rw [integral_sub (window_log z) h,window_integral,window_integral,
    intervalIntegral.integral_comp_add_right Real.log z,integral_log,integral_log]
  unfold logJump
  rw [show -1+z = -(1-z) by ring,Real.log_neg_eq_log,Real.log_neg_eq_log]
  simp only [Real.log_one]
  ring

theorem window_log_shift_ae {h x : ℝ} (hx : x ≠ 0) :
    (fun s => Real.log (x+h/s) - Real.log x) =ᵐ[window]
      (fun s => Real.log (s+h/x) - Real.log s) := by
  filter_upwards [window_avoid 0,window_avoid (-(h/x))] with s hs hs'
  have ha : s + h/x ≠ 0 := mt eq_neg_of_add_eq_zero_left hs'
  have he : x+h/s = x*(s+h/x)/s := by field_simp
  rw [he,Real.log_div (mul_ne_zero hx ha) hs,Real.log_mul hx ha]
  ring

theorem window_log_increment {h x : ℝ} (hx : x ≠ 0) :
    Integrable (fun s => Real.log (x+h/s) - Real.log x) window := by
  have h₁ : Integrable Real.log window := by simpa using window_log 0
  exact ((window_log (h/x)).sub' h₁).congr (window_log_shift_ae hx).symm

theorem window_log_identity {h x : ℝ} (hx : x ≠ 0) :
    (∫ s, Real.log (x+h/s) - Real.log x ∂window) = profile (x/h) := by
  rw [integral_congr_ae (window_log_shift_ae hx),window_log_difference]
  unfold profile
  rw [inv_div]

end Directions.Mantle
