module

public import Directions.Rigidity.Mantle27SoftBasic

/-!
# Differentiating a compact average with continuous source-dependent scales
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.BandGap


open Real Metric
open scoped ComplexConjugate
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {r t : ℝ} {z w a : ℂ} {K : Set ℂ} {σ : ℂ → ℝ}

namespace Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℂ → ℂ × ℝ → E}

def partialMap (F : ℂ → ℂ × ℝ → E) (z : ℂ) (p : ℂ × ℝ) : ℂ →L[ℝ] E :=
  fderiv ℝ (fun x => F x p) z

def average (ν : Measure ℂ) (σ : ℂ → ℝ) (F : ℂ → ℂ × ℝ → E) (z : ℂ) : E :=
  ∫ y, F z (y,σ y) ∂ν

omit [NormedSpace ℝ E] in
theorem joint_scale (hc : Continuous σ) (hp : ∀ y, 0 < σ y)
    (hf : ContinuousOn (Function.uncurry F) (univ ×ˢ domain)) :
    Continuous (Function.uncurry (fun z y => F z (y,σ y))) :=
  hf.comp_continuous (f := fun p : ℂ × ℂ => (p.1,p.2,σ p.2)) (by fun_prop)
    (fun _ => ⟨mem_univ _,mem_univ _,hp _⟩)

theorem continuous_average (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y)
    (hf : ContinuousOn (Function.uncurry F) (univ ×ˢ domain)) :
    Continuous (average ν σ F) := by
  have h := continuous_parametric_integral_of_continuous (μ := ν) (joint_scale hc hp hf) hk
  rw [Measure.restrict_eq_self_of_ae_mem hν] at h
  exact h

omit [NormedSpace ℝ E] in
theorem integrable_scale (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y)
    (hf : ContinuousOn (Function.uncurry F) (univ ×ˢ domain)) (z : ℂ) :
    Integrable (fun y => F z (y,σ y)) ν := by
  have h : Continuous (fun y => F z (y,σ y)) :=
    (joint_scale hc hp hf).comp (continuous_const.prodMk continuous_id)
  rw [← Measure.restrict_eq_self_of_ae_mem hν]
  exact h.continuousOn.integrableOn_compact hk

theorem partial_smooth {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ (n+1) (Function.uncurry F) (univ ×ˢ domain)) :
    ContDiffOn ℝ n (Function.uncurry (partialMap F)) (univ ×ˢ domain) :=
  hf.fderiv_left isOpen_univ

theorem has_average (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y)
    (hf : ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ domain)) (z : ℂ) :
    HasFDerivAt (average ν σ F) (average ν σ (partialMap F) z) z := by
  have h₀ := joint_scale hc hp hf.continuousOn
  have h₁ := joint_scale hc hp (partial_smooth (n := 0) hf).continuousOn
  have hd (y : ℂ) (_ : y ∈ K) : DifferentiableOn ℝ (fun x => F x (y,σ y)) univ :=
    hf.differentiableOn_one.comp (f := fun x : ℂ => (x,y,σ y))
      (by fun_prop) (fun _ _ => ⟨mem_univ _,mem_univ _,hp _⟩)
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := ν)
    (F := fun x y => F x (y,σ y)) (x₀ := z) univ_mem hk hk.measurableSet
    (measure_ne_top ν K) (Subset.refl K) h₀.continuousOn hd h₁.continuousOn
  rw [Measure.restrict_eq_self_of_ae_mem hν] at h
  exact h

end Radial

end Directions.BandGap
