module

public import Directions.Rigidity.Trace27EntropyGrid

/-!
# Boundary flux bounds for first partial derivatives on a square
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Wolff


open Complex Metric
variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h δ r t R M C x y : ℝ}

theorem square_real_integral (f : ℂ → ℝ) (R : ℝ) :
    ∫ z in Q R, f z = ∫ p : ℝ × ℝ in Icc (-R) R ×ˢ Icc (-R) R, f ⟨p.1,p.2⟩ := by
  have hp := MeasurePreserving.symm measurableEquivRealProd volume_preserving_equiv_real_prod
  have he : measurableEquivRealProd.symm ⁻¹' Q R = Icc (-R) R ×ˢ Icc (-R) R := by
    ext p
    change (|p.1| ≤ R ∧ |p.2| ≤ R) ↔ (-R ≤ p.1 ∧ p.1 ≤ R) ∧ (-R ≤ p.2 ∧ p.2 ≤ R)
    simp only [abs_le]
  have h := (hp.restrict_preimage (entropy_Q_compact R).measurableSet).integral_comp' f
  rw [he] at h
  exact h.symm

theorem flux_slice {G : ℝ × ℝ → ℝ} {H : ℝ → ℝ → ℝ} (hR : 0 < R)
    (hc : Continuous G) (hd : ∀ x y, HasDerivAt (H x) (G (x,y)) y)
    (hb : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |H x y| ≤ M) :
    |∫ p in Icc (-R) R ×ˢ Icc (-R) R, G p| ≤ 4*R*M := by
  have hr : -R ≤ R := by linarith only [hR]
  have hi : IntegrableOn G (Icc (-R) R ×ˢ Icc (-R) R) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod ℝ ℝ,setIntegral_prod _ hi,← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const (C := 2*M) measure_Icc_lt_top ?_).trans
  · rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hr)]
    exact le_of_eq (by ring)
  intro x hx
  have h₁ : Continuous fun y => G (x,y) := hc.comp (continuous_const.prodMk continuous_id)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd x y) (h₁.intervalIntegrable _ _),
    Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add (hb _ hx R ⟨hr,le_rfl⟩)
    (hb _ hx (-R) ⟨le_rfl,hr⟩)).trans_eq (two_mul M).symm)

theorem flux_dx (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (h : ∀ z ∈ Q R, |f z| ≤ M) : |∫ z in Q R, dx f z| ≤ 4*R*M := by
  rw [square_real_integral,Measure.volume_eq_prod ℝ ℝ,← setIntegral_prod_swap]
  refine flux_slice (H := fun y x => f ⟨x,y⟩) hR
    ((partial_cont hf 1).comp (equivRealProdCLM.symm.continuous.comp continuous_swap))
    (fun y x => deriv_real (hf.differentiable one_ne_zero) x y) ?_
  exact fun y hy x hx => h ⟨x,y⟩ ⟨abs_le.mpr hx,abs_le.mpr hy⟩

theorem flux_dy (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (h : ∀ z ∈ Q R, |f z| ≤ M) : |∫ z in Q R, dy f z| ≤ 4*R*M := by
  rw [square_real_integral]
  refine flux_slice (H := fun x y => f ⟨x,y⟩) hR
    ((partial_cont hf I).comp equivRealProdCLM.symm.continuous)
    (deriv_imag (hf.differentiable one_ne_zero)) ?_
  exact fun x hx y hy => h ⟨x,y⟩ ⟨abs_le.mpr hx,abs_le.mpr hy⟩

end Directions.Wolff
