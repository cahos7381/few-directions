module

public import Directions.Reduction.Mantle27Profile
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Total variation bounds for a smoothed signed measure
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {μ : Measure ℝ} [SFinite μ] {h : ℝ} {f : ℝ → ℝ}

/-- Positive kernel with integral `profileMass`, concentrated on scale `h`. -/
def smearKernel (h x y : ℝ) : ℝ := h⁻¹ * profile ((x-y)/h)

/-- Smoothing a real signed density with respect to an arbitrary reference measure. -/
def smear (μ : Measure ℝ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, smearKernel h x y * f y ∂μ

theorem smearKernel_nonneg (hh : 0 < h) (x y : ℝ) :
    0 ≤ smearKernel h x y := mul_nonneg (inv_nonneg.mpr hh.le) (profile_nonneg _)

theorem smearKernel_measurable (h : ℝ) :
    Measurable (Function.uncurry (smearKernel h)) :=
  measurable_const.mul (profile_measurable.comp ((measurable_fst.sub measurable_snd).div
    measurable_const))

theorem smearKernel_integrable (hh : 0 < h) (y : ℝ) :
    Integrable (fun x => smearKernel h x y) :=
  ((profile_integrable.comp_div hh.ne').comp_sub_right y).const_mul _

theorem smearKernel_integral (hh : 0 < h) (y : ℝ) :
    (∫ x, smearKernel h x y) = profileMass := by
  unfold smearKernel profileMass
  rw [integral_const_mul,integral_sub_right_eq_self (fun t => profile (t/h)) y,
    Measure.integral_comp_div,smul_eq_mul,abs_of_pos hh,inv_mul_cancel_left₀ hh.ne']

theorem smearKernel_abs_integral (hh : 0 < h) (y : ℝ) (c : ℝ) :
    (∫ x, ‖smearKernel h x y * c‖) = profileMass * ‖c‖ := by
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (smearKernel_nonneg hh _ _),
    integral_mul_const,smearKernel_integral hh]

theorem smear_joint (hh : 0 < h) (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun p : ℝ × ℝ => smearKernel h p.1 p.2 * f p.2) (volume.prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ => smearKernel h p.1 p.2 * f p.2) :=
    (smearKernel_measurable h).mul (hf.comp measurable_snd)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun y => (smearKernel_integrable hh y).mul_const (f y)
  simp_rw [smearKernel_abs_integral hh]
  exact hi.norm.const_mul _

theorem smear_integrable (hh : 0 < h) (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (smear μ h f) :=
  (smear_joint hh hf hi).integral_prod_left

theorem smear_bound (hh : 0 < h) (hf : Measurable f) (hi : Integrable f μ) :
    (∫ x, |smear μ h f x|) ≤ profileMass * ∫ y, |f y| ∂μ := by
  let F := fun p : ℝ × ℝ => smearKernel h p.1 p.2 * f p.2
  have ih : Integrable F (volume.prod μ) := smear_joint hh hf hi
  calc
    _ ≤ ∫ x, ∫ y, ‖F (x,y)‖ ∂μ := by
      apply integral_mono (smear_integrable hh hf hi).abs ih.norm.integral_prod_left
      intro x
      dsimp only
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ = ∫ p, ‖F p‖ ∂volume.prod μ := (integral_prod _ ih.norm).symm
    _ = _ := by
      rw [integral_prod_symm _ ih.norm]
      simp only [F,smearKernel_abs_integral hh,integral_const_mul]
      simp only [Real.norm_eq_abs]

/-- The same operation on a Lebesgue density written as an average of translates. -/
theorem smear_volume (hh : 0 < h) (x : ℝ) (f : ℝ → ℝ) :
    smear volume h f x = ∫ t, profile t * f (x-h*t) := by
  let g := fun t => profile t * f (x-h*t)
  have he : (fun y => smearKernel h x y * f y) =
      (fun y => h⁻¹ * g ((x-y)/h)) := by
    ext y
    dsimp [smearKernel,g]
    rw [mul_div_cancel₀ _ hh.ne',sub_sub_cancel,mul_assoc]
  unfold smear
  rw [he,integral_const_mul,integral_sub_left_eq_self (fun z => g (z/h)) volume x,
    Measure.integral_comp_div,smul_eq_mul,abs_of_pos hh,inv_mul_cancel_left₀ hh.ne']

end Directions.Mantle
