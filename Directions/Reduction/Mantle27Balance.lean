module

public import Directions.Reduction.Mantle27Cross
public import Directions.Reduction.Mantle27Potential

/-!
# Global absolute convergence of the reciprocal shift action
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ}

private def weightedCross (t : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) := crossTerm t p.2 p.1 * f p.2

private theorem weightedCross_le (t : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    (∫ x, ‖weightedCross t f (x,y)‖) ≤
      (4 * capMass * Real.sqrt |t|) * (Real.sqrt |y| * ‖f y‖) := by
  simp only [weightedCross,norm_mul,integral_mul_const]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (crossTerm_bound t y) (norm_nonneg _)

private theorem weightedCross_integrable (t : ℝ) (hb : Balanced μ f) :
    Integrable (weightedCross t f) (volume.prod μ) := by
  have hm : Measurable (weightedCross t f) :=
    (crossTerm_measurable t).mul (hb.measurable.comp measurable_snd)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun y => (crossTerm_integrable t y).mul_const (f y)
  refine (hb.half_moment.const_mul (4 * capMass * Real.sqrt |t|)).mono'
    hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable (ae_of_all _ ?_)
  intro y
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact weightedCross_le t f y

private theorem potential_shift_eq (hb : Balanced μ f) (t : ℝ) :
    (fun x => logPotential μ f x - logPotential μ f (x+t)) =ᵐ[volume]
      (fun x => ∫ y, weightedCross t f (x,y) ∂μ) := by
  have h := (quasiMeasurePreserving_add_right (volume : Measure ℝ) t).ae hb.regular
  filter_upwards [hb.regular,h] with x hx hx'
  have h₀ := hb.integrable.const_mul (Real.log x - Real.log (x+t))
  have he : (fun y => weightedCross t f (x,y)) = (fun y =>
      (Real.log (x-y) * f y - Real.log (x+t-y) * f y) - (Real.log x - Real.log (x+t)) * f y) := by
    ext y
    simp only [weightedCross,crossTerm,sub_mul]
  unfold logPotential
  rw [he,integral_sub (hx.sub' hx') h₀,integral_sub hx hx',integral_const_mul,hb.total,
    mul_zero,sub_zero]

theorem Balanced.shift_integrable (hb : Balanced μ f) (t : ℝ) :
    Integrable (fun x => logPotential μ f x - logPotential μ f (x+t)) :=
  (weightedCross_integrable t hb).integral_prod_left.congr (potential_shift_eq hb t).symm

theorem Balanced.shift_bound (hb : Balanced μ f) (t : ℝ) :
    (∫ x, ‖logPotential μ f x - logPotential μ f (x+t)‖) ≤
      (4 * capMass * Real.sqrt |t|) * ∫ y, Real.sqrt |y| * ‖f y‖ ∂μ := by
  have hi := weightedCross_integrable t hb
  calc
    _ ≤ ∫ x, ∫ y, ‖weightedCross t f (x,y)‖ ∂μ := by
      apply integral_mono_ae (hb.shift_integrable t).norm hi.norm.integral_prod_left
      filter_upwards [potential_shift_eq hb t] with x hx
      rw [hx]
      exact norm_integral_le_integral_norm _
    _ = ∫ p, ‖weightedCross t f p‖ ∂volume.prod μ := (integral_prod _ hi.norm).symm
    _ ≤ _ := by
      rw [integral_prod_symm _ hi.norm,← integral_const_mul]
      exact integral_mono hi.norm.integral_prod_right (hb.half_moment.const_mul _)
        (weightedCross_le t f)

theorem window_inv_sqrt :
    Integrable (fun s : ℝ => (Real.sqrt |s|)⁻¹) window := by
  have hi : IntegrableOn (fun s : ℝ => (Real.sqrt |s|)⁻¹) (Icc (0:ℝ) 1) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1/2:ℝ)) (by norm_num)
    have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h
    apply Integrable.congr hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [abs_of_nonneg hs.1,Real.sqrt_eq_rpow,Real.rpow_neg hs.1]
  have hneg := hi.comp_neg
  simp only [neg_Icc,neg_zero,abs_neg] at hneg
  have h := hneg.union hi
  rw [Icc_union_Icc_eq_Icc (by norm_num : (-1:ℝ) ≤ 0) zero_le_one] at h
  exact h

theorem Balanced.increment_integrable (hb : Balanced μ f) (h : ℝ) :
    Integrable (increment h (logPotential μ f)) (volume.prod window) := by
  have hm := increment_measurable h (logPotential_measurable μ hb.measurable)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun s => hb.shift_integrable (h/s)
  have hj := (window_inv_sqrt.const_mul (4 * capMass * Real.sqrt |h|)).mul_const
    (∫ y, Real.sqrt |y| * ‖f y‖ ∂μ)
  apply hj.mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  apply ae_of_all
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hh := hb.shift_bound (h/s)
  rw [abs_div,Real.sqrt_div (abs_nonneg h),div_eq_mul_inv (Real.sqrt |h|),← mul_assoc] at hh
  exact hh

theorem Balanced.action_integrable (hb : Balanced μ f) {h : ℝ} (hh : 0 < h) :
    Integrable (action (reciprocal h) (logPotential μ f)) (volume.prod volume) :=
  integrable_action hh (logPotential_measurable μ hb.measurable) (hb.increment_integrable h)

theorem Balanced.flux_eq (hb : Balanced μ f) {h : ℝ} (hh : 0 < h) :
    flux volume (reciprocal h) (logPotential μ f) =ᵐ[volume] fun x => -smear μ h f x :=
  (logPotential_flux hh hb.measurable hb.integrable hb.regular).mono fun _ hx => hx.2

end Directions.Mantle
