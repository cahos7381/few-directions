module

public import Directions.Rigidity.JamisonSignedLimit
public import Directions.Rigidity.JamisonProportion
public import Directions.Rigidity.JamisonLayerWindow

/-!
# Identifying the real-slope kernel with the nonreal direction form
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sail

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}


open Trace.SampleScreen

theorem ray_wrap (hv : v.im≠0) (d : ℝ) :
    rayLog v.re |v.im| d = Bearing.kernel v (wrap d) := by
  have hn : v-(d:ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hv (by rw [e];rfl))
  have hm : ‖liftZ (v.re-d) |v.im|‖ = ‖v-(d:ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_liftZ_sq,sq_abs,
      Complex.sq_norm,Complex.normSq_apply]
    simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
    ring
  have hk : ‖liftZ (-d) 1‖ = ‖Directions.axis d‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_liftZ_sq,
      Complex.sq_norm,Complex.normSq_apply,axis_re,axis_im]
    ring
  rw [rayLog,Bearing.kernel,Bearing.form_wrap,norm_div,norm_conj,
    Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr (axis_ne d)),hm,hk]

theorem ray_integrable (hv : v.im≠0) (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Integrable (rayLog v.re |v.im|) σ := by
  have hh : ContinuousOn (Bearing.kernel v) (Metric.sphere 0 1) := by
    apply ContinuousOn.log
    · unfold Bearing.form
      fun_prop
    intro d hd
    exact norm_ne_zero_iff.mpr (Bearing.form_ne hv (by simpa using hd))
  obtain ⟨c,hc⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hh
  apply (integrable_const c).mono' (rayLog_measurable _ _).aestronglyMeasurable
  refine ae_of_all _ fun d => ?_
  rw [ray_wrap hv]
  exact hc _ (by simp [wrap_norm])

theorem law_ray (h : ArcLimit Q Λ) (hn : ∀ᵐ d ∂Λ, d ≠ -1) (hv : v.im≠0) :
    rayPotential (chartLaw Λ) v.re |v.im| = Bearing.potential Λ v := by
  rw [rayPotential,chartLaw,integral_map chart_meas.aemeasurable
    (rayLog_measurable _ _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [h.unit,hn] with d hd he
  rw [ray_wrap hv,wrap_chart hd he]

end Sail

end Directions
