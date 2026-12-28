module

public import Directions.Reduction.Mantle27Residual

/-!
# Elementary primitive for polynomial logarithmic fields
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- A primitive of `t ↦ log |t| * t^n`, continuous also at zero. -/
def logPrimitive (n : ℕ) (t : ℝ) :=
  t^(n+1) / (n+1:ℝ) * (Real.log t - (n+1:ℝ)⁻¹)

theorem continuous_logPrimitive (n : ℕ) : Continuous (logPrimitive n) := by
  have he : logPrimitive n = fun t =>
      (t^n * (t * Real.log t) - t^(n+1) * (n+1:ℝ)⁻¹) / (n+1:ℝ) := by
    ext t
    unfold logPrimitive
    ring
  rw [he]
  exact (((continuous_id'.pow n).mul Real.continuous_mul_log).sub
    ((continuous_id'.pow (n+1)).mul continuous_const)).div_const _

theorem hasDerivAt_logPrimitive (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (logPrimitive n) (Real.log t * t^n) t := by
  have h₀ := (((hasDerivAt_id' t).pow (n+1)).div_const (n+1:ℝ)).mul
    ((Real.hasDerivAt_log ht).sub_const (n+1:ℝ)⁻¹)
  convert h₀ using 1
  · rfl
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply,mul_one]
  have hn : (n+1:ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  ring

theorem interval_log_power {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (n : ℕ) :
    (∫ t in a..b, Real.log t * t^n) = logPrimitive n b - logPrimitive n a := by
  have hi (x y : ℝ) : IntervalIntegrable (fun t => Real.log t * t^n) volume x y :=
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn
      (continuous_id'.pow n).continuousOn
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
    (continuous_logPrimitive n).continuousOn
    (fun _ h => hasDerivAt_logPrimitive n h.2.ne) (hi a 0)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (continuous_logPrimitive n).continuousOn
    (fun _ h => hasDerivAt_logPrimitive n h.1.ne') (hi 0 b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a 0) (hi 0 b),h₁,h₂]
  ring

theorem logPrimitive_neg (n : ℕ) (x : ℝ) :
    logPrimitive n (-x) = (-1:ℝ)^(n+1) * logPrimitive n x := by
  unfold logPrimitive
  rw [Real.log_neg_eq_log,← neg_one_mul x,mul_pow]
  ring

theorem shifted_log_power {x R : ℝ} (hx : |x| < R) (n : ℕ) :
    (∫ y, Real.log (x-y) * (y-x)^n ∂intervalCap R) =
      logPrimitive n (R-x) - (-1:ℝ)^(n+1) * logPrimitive n (R+x) := by
  have hR := (abs_nonneg x).trans hx.le
  have h₁ : -R-x ≤ 0 := sub_nonpos.mpr (abs_lt.mp hx).1.le
  have h₂ : 0 ≤ R-x := sub_nonneg.mpr (abs_lt.mp hx).2.le
  have he (y : ℝ) : Real.log (x-y) = Real.log (y-x) := by
    rw [← Real.log_neg_eq_log (x-y),neg_sub]
  simp_rw [he]
  rw [intervalCap, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (neg_le_self hR),
    intervalIntegral.integral_comp_sub_right (fun t => Real.log t * t^n) x,
    interval_log_power h₁ h₂,show -R-x = -(R+x) by ring,logPrimitive_neg]

end Directions.Mantle
