module

public import Directions.Rigidity.Mantle27Chart

/-!
# The vertical height inequality from finite pencils
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Real
open scoped ComplexConjugate

variable {G : ℂ → ℝ} {F : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {μ : Measure ℝ}
  {U V : Set ℝ} {T x t : ℝ}

theorem Pencil.pair_mean (hp : Pencil G x t) (hg : Measurable G) (ht : 0 < t)
    (ha : Tendsto (fun r => G (liftZ x r)) (𝓝[>] 0) (𝓝 (F x))) :
    Integrable (arcDifference G F x t) turn ∧ 0 ≤ ∫ θ, arcDifference G F x t θ ∂turn := by
  have h₁ := hp.angular hg ht (abs_of_pos ht)
  have h₂ := hp.angular hg ht ((abs_neg t).trans (abs_of_pos ht))
  have h₃ := integrable_const (μ := turn) (2*F x)
  refine ⟨(((h₁.fun_add h₂).sub' h₃).div_const t),?_⟩
  unfold arcDifference
  rw [integral_div,integral_sub (h₁.fun_add h₂) h₃,
    integral_add h₁ h₂,integral_const,smul_eq_mul,turn_real]
  apply div_nonneg _ ht.le
  linarith only [hp.mean hg ht ha,hp.mean_negative hg ht ha]

/-- The real chart is kept strictly inside the complex slope disk. It is enough
to extend F and D by zero outside a slightly larger real chart V. -/
structure NormalData (G : ℂ → ℝ) (μ : Measure ℝ) (F : ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (U V : Set ℝ) (T : ℝ) : Prop where
  positive : 0 < T
  margin : ∀ x ∈ U, closedBall x T ⊆ V
  measurable : Measurable G
  symmetric : ∀ z, G (conj z) = G z
  trace : ∀ᵐ x : ℝ, x ∈ U → Tendsto (fun h => G (liftZ x h)) (𝓝[>] 0) (𝓝 (F x))
  identity : ChartEq G μ F D V T
  error : ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ e t ∧ ∀ x : ℝ, ∀ h ∈ Ioc (0:ℝ) t, -e t ≤ D x h
  pencil : ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) T, Pencil G x t

theorem NormalData.boundary (h : NormalData G μ F D U V T) :
    BoundaryMean turn Real.cos rise μ F U D := by
  refine ⟨h.error,?_⟩
  intro s _ R _ hsub
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.positive)]
    with t ht ht'
  have ht₀ : t ∈ Ioo (0:ℝ) T := ⟨ht,ht'⟩
  filter_upwards [h.trace,h.identity.pair ht₀ h.symmetric] with x hx he hu
  have hp := (h.pencil x (hsub hu) t ht₀).pair_mean h.measurable ht (hx (hsub hu))
  have heq := he (h.margin x (hsub hu))
  exact ⟨hp.1.congr heq.symm,hp.2.trans_eq (integral_congr_ae heq.symm)⟩

theorem NormalData.select [IsFiniteMeasure μ] (h : NormalData G μ F D U V T)
    (hu : IsOpen U) (hb : volume U ≠ ⊤) (hf : Measurable F) (hi : Integrable F)
    (hd : ∀ h ∈ Ioo (0:ℝ) T, Measurable (fun s => D s h))
    (hc : ∀ s ∈ U, ContinuousOn (D s) (Ioo 0 T)) :
    ∀ᵐ s : ℝ, s ∈ U → ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
      ∀ n, 0 < h n ∧ D s (h n) < (μ.rnDeriv volume s).toReal + 1/((n:ℝ)+1) :=
  h.boundary.select turn_sweep hu hb hf hi h.positive hd hc

end Directions.Mantle
