module

public import Directions.Reduction.Mantle27Window
public import Directions.Reduction.Mantle27Flux

/-!
# Change of variables for the truncated real kernel
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Truncated hypersingular kernel on the real line. -/
def reciprocal (h x y : ℝ) : ℝ := if h ≤ |x-y| then ((x-y)^2)⁻¹ else 0

theorem reciprocal_nonneg (h x y : ℝ) : 0 ≤ reciprocal h x y := by
  unfold reciprocal
  split <;> positivity

theorem reciprocal_symm (h x y : ℝ) : reciprocal h x y = reciprocal h y x := by
  unfold reciprocal
  rw [abs_sub_comm,sub_sq_comm]

theorem reciprocal_measurable (h : ℝ) : Measurable (Function.uncurry (reciprocal h)) := by
  have h₀ : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  exact Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp h₀))
    (h₀.pow_const 2).inv measurable_const

private def punctured : Set ℝ := Icc (-1:ℝ) 1 \ {0}

private theorem measurable_punctured : MeasurableSet punctured :=
  measurableSet_Icc.diff (measurableSet_singleton 0)

private theorem ae_punctured : punctured =ᵐ[volume] Icc (-1:ℝ) 1 := by
  filter_upwards [avoid_singleton 0] with t ht
  simp [punctured,ht]

private theorem shift_deriv (h x : ℝ) :
    ∀ s ∈ punctured, HasDerivWithinAt (fun t => x + h/t) (-(h/s^2)) punctured s := by
  intro s hs
  have hs' : s ≠ 0 := hs.2
  simpa only [div_eq_mul_inv,mul_neg] using
    (((hasDerivAt_inv hs').const_mul h).const_add x).hasDerivWithinAt (s := punctured)

private theorem shift_inj {h : ℝ} (hh : 0 < h) (x : ℝ) :
    InjOn (fun s => x + h/s) punctured := by
  intro s hs t ht he
  have h₀ : h/s = h/t := add_left_cancel he
  exact mul_left_cancel₀ hh.ne' ((div_eq_div_iff (show s ≠ 0 from hs.2)
    (show t ≠ 0 from ht.2)).mp h₀).symm

private theorem shifted {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (fun s => x + h/s) '' punctured = {y | h ≤ |x-y|} := by
  ext y
  constructor
  · rintro ⟨s,hs,rfl⟩
    change h ≤ |x-(x+h/s)|
    rw [show x-(x+h/s) = -(h/s) by ring,abs_neg,abs_div,abs_of_pos hh]
    exact (le_div_iff₀ (abs_pos.mpr (show s ≠ 0 from hs.2))).mpr
      (mul_le_of_le_one_right hh.le (abs_le.mpr hs.1))
  intro hy
  change h ≤ |x-y| at hy
  rw [abs_sub_comm] at hy
  have hn := (abs_pos.mp (hh.trans_le hy))
  refine ⟨h/(y-x),⟨?_,div_ne_zero hh.ne' hn⟩,?_⟩
  · apply abs_le.mp
    rw [abs_div,abs_of_pos hh]
    exact (div_le_one (abs_pos.mpr hn)).mpr hy
  dsimp only
  rw [div_div_cancel₀ hh.ne']
  ring

private theorem shift_coefficient {h : ℝ} (hh : 0 < h) (x : ℝ)
    (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) :
    |-(h/s^2)| • (((x-(x+h/s))^2)⁻¹ * f (x+h/s)) =
      h⁻¹ * f (x+h/s) := by
  rw [smul_eq_mul,abs_neg,abs_of_pos (div_pos hh (sq_pos_of_ne_zero hs)),
    show x-(x+h/s) = -(h/s) by ring,neg_sq]
  field_simp

private theorem shell_rewrite (h x : ℝ) (f : ℝ → ℝ) :
    (fun y => reciprocal h x y * f y) =
      {y | h ≤ |x-y|}.indicator (fun y => ((x-y)^2)⁻¹ * f y) := by
  ext y
  by_cases ht : h ≤ |x-y| <;> simp [reciprocal,ht]

private theorem measurable_shell (h x : ℝ) : MeasurableSet {y | h ≤ |x-y|} :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp
    (measurable_const.sub measurable_id'))

theorem reciprocal_integral {h : ℝ} (hh : 0 < h) (x : ℝ) (f : ℝ → ℝ) :
    (∫ y, reciprocal h x y * f y) = h⁻¹ * ∫ s, f (x+h/s) ∂window := by
  rw [shell_rewrite,integral_indicator (measurable_shell h x),← shifted hh x,
    integral_image_eq_integral_abs_deriv_smul measurable_punctured (shift_deriv h x)
      (shift_inj hh x),setIntegral_congr_set ae_punctured,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [window_avoid 0] with s hs
  exact shift_coefficient hh x f hs

theorem reciprocal_integrable {h : ℝ} (hh : 0 < h) (x : ℝ) {f : ℝ → ℝ}
    (hf : Integrable (fun s => f (x+h/s)) window) :
    Integrable (fun y => reciprocal h x y * f y) := by
  rw [shell_rewrite,integrable_indicator_iff (measurable_shell h x),← shifted hh x,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurable_punctured (shift_deriv h x)
      (shift_inj hh x),integrableOn_congr_set_ae ae_punctured]
  apply (hf.const_mul h⁻¹).congr
  filter_upwards [window_avoid 0] with s hs
  exact (shift_coefficient hh x f hs).symm

/-- Unscaled potential difference in the bounded parameter window. -/
def increment (h : ℝ) (u : ℝ → ℝ) (p : ℝ × ℝ) := u p.1 - u (p.1 + h/p.2)

theorem increment_measurable (h : ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (increment h u) :=
  (hu.comp measurable_fst).sub (hu.comp (measurable_fst.add
    (measurable_const.div measurable_snd)))

theorem flux_shift {h : ℝ} (hh : 0 < h) (u : ℝ → ℝ) (x : ℝ) :
    flux volume (reciprocal h) u x =
      h⁻¹ * ∫ s, increment h u (x,s) ∂window :=
  reciprocal_integral hh x (fun y => u x - u y)

theorem integral_abs_action {h : ℝ} (hh : 0 < h) (u : ℝ → ℝ) (x : ℝ) :
    (∫ y, ‖action (reciprocal h) u (x,y)‖) =
      h⁻¹ * ∫ s, ‖increment h u (x,s)‖ ∂window := by
  simp only [action,norm_mul,Real.norm_eq_abs,abs_of_nonneg (reciprocal_nonneg h x _)]
  exact reciprocal_integral hh x (fun y => |u x - u y|)

theorem integrable_action {h : ℝ} (hh : 0 < h) {u : ℝ → ℝ} (hu : Measurable u)
    (hi : Integrable (increment h u) (volume.prod window)) :
    Integrable (action (reciprocal h) u) (volume.prod volume) := by
  have hm : Measurable (action (reciprocal h) u) :=
    (reciprocal_measurable h).mul ((hu.comp measurable_fst).sub (hu.comp measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hi.prod_right_ae] with x hx
    exact reciprocal_integrable hh x (f := fun y => u x - u y) hx
  simp_rw [integral_abs_action hh]
  exact hi.norm.integral_prod_left.const_mul h⁻¹

theorem flux_log {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    flux volume (reciprocal h) Real.log x = -(h⁻¹ * profile (x/h)) := by
  rw [flux_shift hh, ← window_log_identity hx, ← mul_neg, ← integral_neg]
  simp only [increment, neg_sub]

end Directions.Mantle
