module

public import Directions.Reduction.Mantle27CapLog

/-!
# The square-root L¹ bound for a centered logarithmic shift
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Remove the value at the origin. This centers a shift of the logarithm
without changing its integral against any balanced finite signed measure. -/
def crossTerm (t y x : ℝ) :=
  (Real.log (x-y) - Real.log (x+t-y)) - (Real.log x - Real.log (x+t))

private def cover (t y x : ℝ) :=
  (capLog (t*y) (x-y) + capLog (t*y) (x+t)) +
  (capLog (-(t*y)) x + capLog (-(t*y)) (x+t-y))

private theorem cover_integrable (t y : ℝ) : Integrable (cover t y) :=
  (((capLog_integrable (t*y)).comp_sub_right y).add
    ((capLog_integrable (t*y)).comp_add_right t)).add
    ((capLog_integrable (-(t*y))).add
      (((capLog_integrable (-(t*y))).comp_sub_right y).comp_add_right t))

private theorem cover_integral (t y : ℝ) :
    (∫ x, cover t y x) = 4 * capMass * Real.sqrt |t| * Real.sqrt |y| := by
  have h₁ := (capLog_integrable (t*y)).comp_sub_right y
  have h₂ := (capLog_integrable (t*y)).comp_add_right t
  have h₃ := capLog_integrable (-(t*y))
  have h₄ := (h₃.comp_sub_right y).comp_add_right t
  have ha : Integrable (fun x => capLog (t*y) (x-y) + capLog (t*y) (x+t)) := h₁.add h₂
  have hb : Integrable (fun x => capLog (-(t*y)) x + capLog (-(t*y)) (x+t-y)) := h₃.add h₄
  unfold cover
  rw [integral_add ha hb,integral_add h₁ h₂,integral_add h₃ h₄,
    integral_sub_right_eq_self (capLog (t*y)) y,integral_add_right_eq_self (capLog (t*y)) t,
    integral_add_right_eq_self (fun z => capLog (-(t*y)) (z-y)) t,
    integral_sub_right_eq_self (capLog (-(t*y))) y,capLog_integral,capLog_integral,abs_neg,
    abs_mul,Real.sqrt_mul (abs_nonneg t)]
  ring

private theorem crossTerm_le {x t y : ℝ} (h₁ : x-y ≠ 0) (h₂ : x+t ≠ 0)
    (h₃ : x ≠ 0) (h₄ : x+t-y ≠ 0) : ‖crossTerm t y x‖ ≤ cover t y x := by
  have he : (x-y)*(x+t)/(x*(x+t-y)) = 1 + -(t*y)/(x*(x+t-y)) := by
    field_simp
    ring
  have he' : x*(x+t-y)/((x-y)*(x+t)) = 1 + (t*y)/((x-y)*(x+t)) := by
    field_simp
    ring
  have h := capLog_ratio h₃ h₄ (-(t*y))
  have h' := capLog_ratio h₁ h₂ (t*y)
  rw [← he,Real.log_div (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₄),
    Real.log_mul h₁ h₂,Real.log_mul h₃ h₄] at h
  rw [← he',Real.log_div (mul_ne_zero h₃ h₄) (mul_ne_zero h₁ h₂),
    Real.log_mul h₃ h₄,Real.log_mul h₁ h₂] at h'
  rw [Real.norm_eq_abs]
  unfold crossTerm cover
  apply abs_le.mpr
  constructor
  · linarith only [h',capLog_nonneg (-(t*y)) x,capLog_nonneg (-(t*y)) (x+t-y)]
  linarith only [h,capLog_nonneg (t*y) (x-y),capLog_nonneg (t*y) (x+t)]

private theorem crossTerm_le_ae (t y : ℝ) :
    ∀ᵐ x : ℝ, ‖crossTerm t y x‖ ≤ cover t y x := by
  filter_upwards [avoid_singleton y,avoid_singleton (-t),avoid_singleton 0,
    avoid_singleton (y-t)] with x h₁ h₂ h₃ h₄
  exact crossTerm_le (sub_ne_zero.mpr h₁) (mt eq_neg_of_add_eq_zero_left h₂)
    h₃ (by intro h; apply h₄; linarith only [h])

theorem crossTerm_measurable (t : ℝ) :
    Measurable (fun p : ℝ × ℝ => crossTerm t p.2 p.1) := by
  unfold crossTerm
  have h := Real.measurable_log
  exact ((h.comp (measurable_fst.sub measurable_snd)).sub
    (h.comp ((measurable_fst.add measurable_const).sub measurable_snd))).sub
      ((h.comp measurable_fst).sub (h.comp (measurable_fst.add measurable_const)))

theorem crossTerm_integrable (t y : ℝ) : Integrable (crossTerm t y) :=
  (cover_integrable t y).mono'
    ((crossTerm_measurable t).comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
      (crossTerm_le_ae t y)

theorem crossTerm_bound (t y : ℝ) :
    (∫ x, ‖crossTerm t y x‖) ≤ 4 * capMass * Real.sqrt |t| * Real.sqrt |y| :=
  (integral_mono_ae (crossTerm_integrable t y).norm (cover_integrable t y)
    (crossTerm_le_ae t y)).trans_eq (cover_integral t y)

end Directions.Mantle
