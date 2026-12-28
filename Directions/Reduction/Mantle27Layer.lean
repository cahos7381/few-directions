module

public import Directions.Reduction.Mantle27Jump
public import Directions.Reduction.Mantle27Shift
public import Directions.Reduction.Mantle27Smear

/-!
# Action of the truncated kernel on signed logarithmic potentials
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ} {x h : ℝ}

def logPotential (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, Real.log (x-y) * f y ∂μ

def LogRegular (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᵐ x : ℝ, Integrable (fun y => Real.log (x-y) * f y) μ

theorem logPotential_measurable (μ : Measure ℝ) [SFinite μ] (hf : Measurable f) :
    Measurable (logPotential μ f) := by
  have h : Measurable (fun p : ℝ × ℝ => Real.log (p.1-p.2) * f p.2) :=
    (Real.measurable_log.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private def layer (h x : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :=
  (Real.log ((x-p.2)+h/p.1) - Real.log (x-p.2)) * f p.2

private theorem measurable_layer (h x : ℝ) (hf : Measurable f) : Measurable (layer h x f) := by
  have hm : Measurable (fun p : ℝ × ℝ => x-p.2) := measurable_const.sub measurable_snd
  exact ((Real.measurable_log.comp (hm.add (measurable_const.div measurable_fst))).sub
    (Real.measurable_log.comp hm)).mul (hf.comp measurable_snd)

private theorem layer_integrable (hh : 0 < h) (hf : Measurable f) (hi : Integrable f μ)
    (hd : ∀ᵐ y ∂μ, x-y ≠ 0)
    (hs : Integrable (fun y => smearKernel h x y * f y) μ) :
    Integrable (layer h x f) (window.prod μ) := by
  have hm := (measurable_layer h x hf).stronglyMeasurable
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hd] with y hy
    exact (window_log_increment (h := h) hy).mul_const (f y)
  apply ((hs.norm.const_mul h).add (hi.norm.const_mul (2 * ∫ s, logSpike s))).mono'
    hm.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards [hd] with y hy
  simp only [layer,norm_mul,integral_mul_const,Pi.add_apply]
  rw [Real.norm_eq_abs (smearKernel h x y), abs_of_nonneg (smearKernel_nonneg hh x y),
    Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),norm_norm]
  have h₀ := mul_le_mul_of_nonneg_right (window_abs_increment (h := h) hy) (norm_nonneg (f y))
  rw [add_mul] at h₀
  unfold smearKernel
  rw [← mul_assoc h, mul_inv_cancel_left₀ hh.ne']
  exact h₀

omit [SFinite μ] in
private theorem layer_row (ix : Integrable (fun y => Real.log (x-y) * f y) μ) {s : ℝ}
    (ih : Integrable (fun y => layer h x f (s,y)) μ) :
    (∫ y, layer h x f (s,y) ∂μ) = -increment h (logPotential μ f) (x,s) := by
  have it : Integrable (fun y => Real.log (x+h/s-y) * f y) μ := by
    convert ih.add ix using 1
    ext y
    simp only [layer,Pi.add_apply,sub_mul,sub_add_cancel]
    rw [show x+h/s-y = (x-y)+h/s by ring]
  simp only [increment,neg_sub,logPotential,← integral_sub it ix]
  congr 1
  ext y
  dsimp [layer]
  rw [sub_mul,show x+h/s-y = (x-y)+h/s by ring]

/-- The formula is local in the observer. It does not require compact support
or a vanishing total charge. Those hypotheses arise in the global L¹ estimate. -/
theorem logPotential_flux (hh : 0 < h) (hf : Measurable f) (hi : Integrable f μ)
    (hr : LogRegular μ f) :
    ∀ᵐ x : ℝ, Integrable (fun s => increment h (logPotential μ f) (x,s)) window ∧
      flux volume (reciprocal h) (logPotential μ f) x = -smear μ h f x := by
  filter_upwards [avoid_diagonal μ,(smear_joint hh hf hi).prod_right_ae,hr] with x hd hs ix
  have ik := layer_integrable hh hf hi hd hs
  have he : (fun s => ∫ y, layer h x f (s,y) ∂μ) =ᵐ[window]
      (fun s => -increment h (logPotential μ f) (x,s)) := by
    filter_upwards [ik.prod_right_ae] with s h₀
    exact layer_row ix h₀
  have hj : (∫ y, ∫ s, layer h x f (s,y) ∂window ∂μ) = h * smear μ h f x := by
    unfold smear
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hd] with y hy
    simp only [layer,integral_mul_const,window_log_identity hy,smearKernel]
    rw [← mul_assoc h,mul_inv_cancel_left₀ hh.ne']
  constructor
  · have h₀ := (ik.integral_prod_left.congr he).neg
    exact h₀.congr (ae_of_all _ fun s => neg_neg _)
  rw [← integral_prod_symm _ ik,integral_prod _ ik,integral_congr_ae he,integral_neg] at hj
  rw [flux_shift hh, neg_eq_iff_eq_neg.mp hj, mul_neg,inv_mul_cancel_left₀ hh.ne']

end Directions.Mantle
