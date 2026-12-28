module

public import Directions.Reduction.Mantle27Layer

/-!
# Balanced logarithmic potentials with finite first moment
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ}

/-- A finite signed density with total weight zero and a finite first moment. -/
structure Balanced (μ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f μ
  moment : Integrable (fun y => |y| * |f y|) μ
  total : (∫ y, f y ∂μ) = 0

omit [SFinite μ] in
theorem balanced_of_bounded (hf : Measurable f) (hi : Integrable f μ)
    (ht : (∫ y, f y ∂μ) = 0) {B : ℝ} (hb : ∀ᵐ y ∂μ, f y ≠ 0 → |y| ≤ B) :
    Balanced μ f := by
  refine ⟨hf,hi,?_,ht⟩
  have hc : Measurable (fun y => |y| * |f y|) :=
    continuous_abs.measurable.mul (continuous_abs.measurable.comp hf)
  apply (hi.abs.const_mul B).mono' hc.aestronglyMeasurable
  filter_upwards [hb] with y hy
  rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_abs]
  by_cases h : f y = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (hy h) (abs_nonneg _)

omit [SFinite μ] in
theorem Balanced.half_moment (hb : Balanced μ f) :
    Integrable (fun y => Real.sqrt |y| * ‖f y‖) μ := by
  have hm : Measurable (fun y => Real.sqrt |y| * ‖f y‖) :=
    (Real.continuous_sqrt.comp continuous_abs).measurable.mul hb.measurable.norm
  apply (hb.integrable.abs.add hb.moment).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro y
  simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply]
  have h : Real.sqrt |y| ≤ 1 + |y| := Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith only [abs_nonneg y,sq_nonneg |y|]⟩
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg (f y))

theorem logSpike_measurable : Measurable logSpike :=
  measurable_const.max Real.measurable_log.neg

theorem spike_joint (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun p : ℝ × ℝ => logSpike (p.1-p.2) * f p.2) (volume.prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ => logSpike (p.1-p.2) * f p.2) :=
    (logSpike_measurable.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun y => (logSpike_integrable.comp_sub_right y).mul_const (f y)
  simp only [norm_mul,integral_mul_const]
  simp_rw [integral_sub_right_eq_self (fun z => ‖logSpike z‖)]
  exact hi.norm.const_mul _

theorem log_abs_bound (x y : ℝ) :
    ‖Real.log (x-y)‖ ≤ |x| + |y| + ‖logSpike (x-y)‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (logSpike_nonneg _)]
  have h₀ : -Real.log (x-y) ≤ logSpike (x-y) := le_max_right ..
  have h₁ := Real.log_le_self (abs_nonneg (x-y))
  rw [Real.log_abs] at h₁
  apply abs_le.mpr
  constructor
  · linarith only [h₀,abs_nonneg x,abs_nonneg y]
  exact (h₁.trans (abs_sub _ _)).trans (le_add_of_nonneg_right (logSpike_nonneg _))

theorem Balanced.regular (hb : Balanced μ f) : LogRegular μ f := by
  filter_upwards [(spike_joint hb.measurable hb.integrable).prod_right_ae] with x hx
  have hm : Measurable (fun y => Real.log (x-y) * f y) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id')).mul hb.measurable
  apply (((hb.integrable.abs.const_mul |x|).add hb.moment).add hx.norm).mono'
    hm.aestronglyMeasurable
  apply ae_of_all
  intro y
  have h := mul_le_mul_of_nonneg_right (log_abs_bound x y) (norm_nonneg (f y))
  simp only [norm_mul,Pi.add_apply]
  simpa only [add_mul,Real.norm_eq_abs] using h

end Directions.Mantle
