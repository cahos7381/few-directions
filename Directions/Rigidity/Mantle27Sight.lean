module

public import Directions.Rigidity.Mantle27Observer
public import Directions.Rigidity.Mantle27Dual

/-!
# Rows of a bounded angular average
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {μ : Measure ℂ} {S T : Set ℂ} {p q : ℂ}
  {s h L : ℝ} {σ : Measure ℝ} {F : ℝ → ℝ}

def eyeKernel (F : ℝ → ℝ) (p q : ℂ) :=
  if p.re = q.re then 0 else F (rawDirection p q)

theorem eyeKernel_measurable (hF : Measurable F) : Measurable (Function.uncurry (eyeKernel F)) := by
  unfold Function.uncurry eyeKernel rawDirection
  apply Measurable.ite
  · apply measurableSet_eq_fun <;> fun_prop
  · exact measurable_const
  exact hF.comp (by fun_prop)

theorem eyeKernel_symmetric (F : ℝ → ℝ) (p q : ℂ) :
    eyeKernel F p q = eyeKernel F q p := by
  unfold eyeKernel rawDirection
  rw [← neg_div_neg_eq (q.im-p.im) (q.re-p.re),neg_sub,neg_sub]
  by_cases h : p.re = q.re <;> simp [h,Ne.symm]

theorem eyeKernel_nonneg (hF : ∀ r, 0 ≤ F r) (p q : ℂ) : 0 ≤ eyeKernel F p q := by
  unfold eyeKernel
  split
  · exact le_rfl
  exact hF _

theorem eyeKernel_seen (hF : Measurable F) (hS : MeasurableSet S) (p : ℂ) :
    potential μ (eyeKernel F) (mark S) p = ∫ d, F d ∂seen μ S p := by
  rw [seen,integral_map (rawDirection_measurable p).aemeasurable hF.aestronglyMeasurable,
    ← integral_indicator (sightline_measurable hS p)]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  by_cases h₁ : q ∈ S <;> by_cases h₂ : p.re = q.re <;>
    simp [sightline,mark,eyeKernel,h₁,h₂]

theorem eyeKernel_integrable (hF : Measurable F)
    (hi : Integrable F (seen μ univ p)) : Integrable (eyeKernel F p) μ := by
  have hm := sightline_measurable MeasurableSet.univ p
  have he : eyeKernel F p = (sightline univ p).indicator (F ∘ rawDirection p) := by
    ext q
    by_cases h : p.re = q.re <;> simp [sightline,eyeKernel,h]
  rw [he,integrable_indicator_iff hm]
  exact (integrable_map_measure hF.aestronglyMeasurable
    (rawDirection_measurable p).aemeasurable).mp hi

theorem eyeKernel_rowBound {C : ℝ}
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hC : 0 < C)
    (hm : Measurable F) (hn : ∀ r, 0 ≤ F r) (hi : Integrable F σ)
    (hb : (∫ d, F d ∂σ) ≤ C) :
    RowBound μ (eyeKernel F) C := by
  refine ⟨hC,eyeKernel_measurable hm,eyeKernel_nonneg hn,eyeKernel_symmetric F,?_⟩
  filter_upwards [hv] with p hp
  refine ⟨eyeKernel_integrable hm (hi.mono_measure hp),?_⟩
  have he := eyeKernel_seen (μ := μ) hm MeasurableSet.univ p
  simp only [potential,mark,indicator_univ,mul_one] at he
  rw [he]
  exact (integral_mono_measure hp (ae_of_all _ hn) hi).trans hb

end Directions.Mantle
