module

public import Directions.Reduction.Mantle27Difference
public import Directions.Reduction.Mantle27Shift

/-!
# The uniform L¹ error bound for the truncated kernel
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {h : ℝ} {f g k : ℝ → ℝ}

theorem reciprocal_at_zero (hh : 0 < h) :
    Integrable (reciprocal h 0) ∧ (∫ s, reciprocal h 0 s) = h⁻¹ * 2 := by
  have h₁ := reciprocal_integrable hh 0 (f := fun _ => 1) (integrable_const 1)
  have h₂ := reciprocal_integral hh 0 (fun _ => 1)
  rw [window_integral,integral_one] at h₂
  norm_num at h₁ h₂
  exact ⟨h₁,h₂⟩

private def majorant (h A B s : ℝ) :=
  (Icc (-h) h).indicator (fun _ => 4*A) s + (B*h^2) * reciprocal h 0 s

private theorem majorant_estimate (hh : 0 < h) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Integrable (majorant h A B) window ∧
      (∫ s, majorant h A B s ∂window) ≤ 2*h * (4*A+B) := by
  have h₁ := (integrable_indicator_iff (μ := volume) measurableSet_Icc).mpr
    (show IntegrableOn (fun _ => 4*A) (Icc (-h) h) from integrableOn_const)
  have h₂ := (reciprocal_at_zero hh).1.const_mul (B*h^2)
  have hi : Integrable (majorant h A B) := h₁.add h₂
  have hn : 0 ≤ᵐ[volume] majorant h A B := by
    apply ae_of_all
    intro s
    exact add_nonneg (indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) ha) _)
      (mul_nonneg (by positivity) (reciprocal_nonneg h 0 s))
  refine ⟨hi.mono_measure Measure.restrict_le_self,
    (integral_mono_measure Measure.restrict_le_self hn hi).trans ?_⟩
  unfold majorant
  rw [integral_add h₁ h₂,integral_indicator_const _ measurableSet_Icc,integral_const_mul,
    (reciprocal_at_zero hh).2,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  field_simp
  exact le_of_eq (by ring)

private theorem symmetric_majorant (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k)
    (hi : Integrable f) (ik : Integrable k) (h s : ℝ) :
    (∫ x, ‖symmetric f (h/s) x‖) ≤ majorant h (∫ x, ‖f x‖) (∫ x, ‖k x‖) s := by
  unfold majorant
  by_cases he : |s| ≤ h
  · rw [indicator_of_mem (show s ∈ Icc (-h) h from abs_le.mp he)]
    apply (symmetric_bound hi _).trans
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (integral_nonneg fun _ =>
      norm_nonneg _) (sq_nonneg _)) (reciprocal_nonneg h 0 s))
  apply (symmetric_quadratic hf hg hk ik _).trans
  rw [indicator_of_notMem (show s ∉ Icc (-h) h from fun h' => he (abs_le.mpr h')),
    zero_add,reciprocal,zero_sub,abs_neg,ite_eq_left (lt_of_not_ge he).le,neg_sq,div_pow,
    div_eq_mul_inv,mul_assoc]

theorem increment_of_integrable (h : ℝ) (hf : Measurable f) (hi : Integrable f) :
    Integrable (increment h f) (volume.prod window) := by
  have hm := increment_measurable h hf
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun s => hi.sub' (hi.comp_add_right (h/s))
  apply (integrable_const (μ := window) (2 * ∫ x, ‖f x‖)).mono'
    hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  apply ae_of_all
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hj := hi.comp_add_right (h/s)
  refine (integral_mono (hi.sub' hj).norm (hi.norm.add hj.norm)
    (fun _ => norm_sub_le _ _)).trans ?_
  change (∫ x, ‖f x‖ + ‖f (x+h/s)‖) ≤ _
  rw [integral_add hi.norm hj.norm,integral_add_right_eq_self (fun z => ‖f z‖) _,two_mul]

private def central (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) := symmetric f (h/p.2) p.1

private theorem central_add (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    central h f p = increment h f p + increment (-h) f p := by
  simp only [central,symmetric,increment,neg_div]

private theorem central_integrable (h : ℝ) (hf : Measurable f) (hi : Integrable f) :
    Integrable (central h f) (volume.prod window) :=
  ((increment_of_integrable h hf hi).add (increment_of_integrable (-h) hf hi)).congr
    (ae_of_all _ fun p => (central_add h f p).symm)

private theorem central_integral (hh : 0 < h) (hf : Measurable f) (hi : Integrable f) :
    ∀ᵐ x : ℝ, (∫ s, central h f (x,s) ∂window) =
      (2*h) * flux volume (reciprocal h) f x := by
  filter_upwards [(increment_of_integrable h hf hi).prod_right_ae,
    (increment_of_integrable (-h) hf hi).prod_right_ae] with x hx hy
  have he : (∫ s, increment (-h) f (x,s) ∂window) =
      ∫ s, increment h f (x,s) ∂window := by
    have hz : (fun s => increment (-h) f (x,s)) =
        (fun s => increment h f (x,-s)) := by
      ext s
      simp only [increment,neg_div,div_neg]
    rw [hz,window_integral,window_integral,
      intervalIntegral.integral_comp_neg (fun s => increment h f (x,s)),neg_neg]
  simp_rw [central_add]
  rw [integral_add hx hy,he,flux_shift hh,mul_assoc 2 h,mul_inv_cancel_left₀ hh.ne',two_mul]

/-- Uniform in the truncation parameter. Smoothness is only needed through the
fundamental theorem of calculus for the first two derivatives. -/
theorem smooth_flux_bound (hh : 0 < h) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k)
    (hi : Integrable f) (ik : Integrable k) :
    (∫ x, |flux volume (reciprocal h) f x|) ≤
      4 * (∫ x, ‖f x‖) + ∫ x, ‖k x‖ := by
  have hm := (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).measurable
  have hj := central_integrable h hm hi
  obtain ⟨ia,ha⟩ := majorant_estimate hh
    (integral_nonneg (μ := volume) fun x => norm_nonneg (f x))
    (integral_nonneg (μ := volume) fun x => norm_nonneg (k x))
  have ih := integrable_flux (integrable_action hh hm (increment_of_integrable h hm hi))
  apply (mul_le_mul_iff_right₀ (mul_pos zero_lt_two hh)).mp
  calc
    _ = ∫ x, 2*h * |flux volume (reciprocal h) f x| := (integral_const_mul _ _).symm
    _ ≤ ∫ x, ∫ s, ‖central h f (x,s)‖ ∂window := by
      apply integral_mono_ae (ih.abs.const_mul _) hj.norm.integral_prod_left
      filter_upwards [central_integral hh hm hi] with x hx
      have h₀ := norm_integral_le_integral_norm (μ := window) (fun s => central h f (x,s))
      rwa [hx,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos zero_lt_two hh)] at h₀
    _ = ∫ p, ‖central h f p‖ ∂volume.prod window := (integral_prod _ hj.norm).symm
    _ ≤ _ := by
      rw [integral_prod_symm _ hj.norm]
      exact (integral_mono hj.norm.integral_prod_right ia
        (symmetric_majorant hf hg hk hi ik h)).trans ha

end Directions.Mantle
