module

public import Directions.Rigidity.Mantle27PushMax

/-!
# Uniform logarithmic row bounds pass to every projected mask
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {σ : Measure ℝ} [IsFiniteMeasure σ] {B M : ℝ}

def PlaneLogBound (μ : Measure ℂ) (M : ℝ) : Prop :=
  ∀ᵐ p ∂μ, Integrable (logDistance id p) μ ∧
    (∫ q, ‖logDistance id p q‖ ∂μ) ≤ M

omit [IsFiniteMeasure μ] in
theorem ray_row {x : ℂ} (hv : seen μ univ x ≤ σ) (hs : BoxData σ s L) :
    Integrable (eyeKernel (rayLog s 0) x) μ ∧
      (∫ q, ‖eyeKernel (rayLog s 0) x q‖ ∂μ) ≤ ∫ d, ‖rayLog s 0 d‖ ∂σ := by
  refine ⟨eyeKernel_integrable (rayLog_measurable _ _) (hs.real_log.mono_measure hv),?_⟩
  have he := eyeKernel_seen (μ := μ) ((rayLog_measurable s 0).norm) MeasurableSet.univ x
  simp only [potential,mark,indicator_univ,mul_one,Real.norm_eq_abs] at he ⊢
  simp_rw [eyeKernel_abs,he]
  exact integral_mono_measure hv (ae_of_all _ (fun _ => abs_nonneg _)) hs.real_log.abs

theorem PlaneLogBound.real_rows (hm : PlaneLogBound μ M) (hp : PointLaw μ B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) :
    ∀ᵐ p ∂μ, Integrable (logDistance (project s) p) μ ∧
      (∫ q, ‖logDistance (project s) p q‖ ∂μ) ≤ M + ∫ d, ‖rayLog s 0 d‖ ∂σ := by
  filter_upwards [hm,hv,Measure.ae_ae_of_ae_prod (hp.real hv hs)] with p h₁ h₂ hn
  obtain ⟨hi,hb⟩ := ray_row h₂ hs
  have he : logDistance (project s) p =ᵐ[μ]
      fun q => logDistance id p q + eyeKernel (rayLog s 0) p q := by
    filter_upwards [hn] with q hq
    have hh : liftZ s 0 = s := by simp [liftZ]
    have hx := chart_log (s := s) (h := 0) (p := p) (q := q) (by rwa [hh])
    rw [hh] at hx
    exact hx
  have ht := (h₁.1.fun_add hi).congr he.symm
  refine ⟨ht,le_trans (integral_mono_ae ht.norm (h₁.1.norm.fun_add hi.norm) ?_) ?_⟩
  · filter_upwards [he] with q hq
    rw [hq]
    exact norm_add_le _ _
  rw [integral_add h₁.1.norm hi.norm]
  exact add_le_add h₁.2 hb

theorem PlaneLogBound.projection (hm : PlaneLogBound μ M) (hp : PointLaw μ B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) :
    LogBound (μ.map (realCoord s)) (M + ∫ d, ‖rayLog s 0 d‖ ∂σ) := by
  have hπ := (realCoord_continuous s).measurable
  have hk : Measurable (Function.uncurry logPair) :=
    Real.measurable_log.comp (measurable_fst.sub measurable_snd)
  have hk' : StronglyMeasurable (Function.uncurry (fun x y => ‖logPair x y‖)) :=
    hk.stronglyMeasurable.norm
  have hx : MeasurableSet {x | Integrable (logPair x) (μ.map (realCoord s)) ∧
      (∫ y, ‖logPair x y‖ ∂μ.map (realCoord s)) ≤ M + ∫ d, ‖rayLog s 0 d‖ ∂σ} :=
    (measurableSet_integrable hk.stronglyMeasurable).inter
      (measurableSet_le hk'.integral_prod_right.measurable measurable_const)
  unfold LogBound
  apply (ae_map_iff hπ.aemeasurable hx).mpr
  filter_upwards [hm.real_rows hp hv hs] with p h
  have he : logDistance (project s) p = logPair (realCoord s p) ∘ realCoord s :=
    funext (fun q => realCoord_log _ _ _)
  rw [he] at h
  have hz : Measurable (logPair (realCoord s p)) := hk.of_uncurry_left
  rw [integrable_map_measure hz.aestronglyMeasurable hπ.aemeasurable,
    integral_map hπ.aemeasurable hz.norm.aestronglyMeasurable]
  exact h

end Directions.Mantle
