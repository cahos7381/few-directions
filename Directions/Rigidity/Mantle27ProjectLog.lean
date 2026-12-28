module

public import Directions.Rigidity.Mantle27Separation

/-!
# Decomposing a projected logarithm into distance and angle
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z : ℂ}

theorem base_projection (p : ℂ) : project Complex.I p = Complex.I * p := by
  unfold project
  apply Complex.ext <;> simp

theorem norm_base_pair (p q : ℂ) :
    ‖project (liftZ 0 1) p - project (liftZ 0 1) q‖ = ‖p-q‖ := by
  rw [show liftZ 0 1 = Complex.I by simp [liftZ],base_projection,base_projection,← mul_sub,
    norm_mul,Complex.norm_I,one_mul]

theorem chart_log (hp : project (liftZ s h) p ≠ project (liftZ s h) q) :
    logDistance (project (liftZ s h)) p q = logDistance id p q +
      eyeKernel (rayLog s h) p q := by
  unfold logDistance eyeKernel
  by_cases hx : p.re = q.re
  · rw [ite_eq_left hx,add_zero,id_eq,id_eq,← norm_base_pair p q]
    simp [project,hx,sub_sub_sub_cancel_left]
  rw [ite_eq_right hx,id_eq,id_eq,← norm_base_pair p q,projected_pair hx,projected_pair hx,
    norm_mul,norm_mul,zero_sub,← show slope p q = rawDirection p q from slope_fraction hx]
  have h₀ : ‖((p.re-q.re : ℝ):ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx))
  have h₁ : ‖liftZ (s-slope p q) h‖ ≠ 0 := by
    intro he
    apply sub_ne_zero.mpr hp
    rw [projected_pair hx,norm_eq_zero.mp he,mul_zero]
  have h₂ : ‖liftZ (-slope p q) 1‖ ≠ 0 := (zero_lt_one.trans_le (unit_height_lb _)).ne'
  rw [log_mul h₀ h₁,log_mul h₀ h₂,rayLog]
  ring

theorem eyeKernel_abs {F : ℝ → ℝ} (p q : ℂ) :
    |eyeKernel F p q| = eyeKernel (fun r => |F r|) p q := by
  unfold eyeKernel
  split <;> simp

omit [IsFiniteMeasure σ] in
theorem eyeKernel_prod {F : ℝ → ℝ}
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hm : Measurable F) (hi : Integrable F σ) :
    Integrable (Function.uncurry (eyeKernel F)) (μ.prod μ) := by
  have hb : 0 < (∫ d, |F d| ∂σ)+1 := add_pos_of_nonneg_of_pos
    (integral_nonneg fun _ => abs_nonneg _) zero_lt_one
  have hr := eyeKernel_rowBound hv hb (continuous_abs.measurable.comp hm) (fun _ => abs_nonneg _) hi.abs (lt_add_one _).le
  apply hr.integrable.mono' (eyeKernel_measurable hm).aestronglyMeasurable
  exact ae_of_all _ fun _ => by rw [Real.norm_eq_abs,Function.uncurry_apply_pair,eyeKernel_abs]; exact le_rfl

theorem PointLaw.real_log (hp : PointLaw μ B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) :
    Integrable (Function.uncurry (logDistance (project s))) (μ.prod μ) := by
  apply (hp.log.add (eyeKernel_prod hv (rayLog_measurable s 0) hs.real_log)).congr
  filter_upwards [hp.real hv hs] with p h
  have he : liftZ s 0 = s := by simp [liftZ]
  have ht := chart_log (s := s) (h := 0) (p := p.1) (q := p.2) (by rwa [he])
  rw [he] at ht
  exact ht.symm

end Directions.Mantle
