module

public import Directions.Rotation.Kinetic27Control

/-!
# The fundamental theorem for functions controlled by a clock
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

variable {σ : Measure ℝ} {C s t : ℝ} {f g : ℝ → ℝ}

variable [IsFiniteMeasure σ]

theorem Controlled.deriv_repr (h : Controlled σ C f) (ha : σ ≪ volume) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ ≪ volume ∧
      (∀ s t : ℝ, s ≤ t → μ.real (Ioc s t) = (C*lineCDF σ t+f t) - (C*lineCDF σ s+f s)) ∧
      ∀ᵐ x : ℝ, HasDerivAt f (lineDensity μ x - C*lineDensity σ x) x := by
  obtain ⟨μ,hμ,hac,he⟩ := h.lift ha
  refine ⟨μ,hμ,hac,he,?_⟩
  filter_upwards [lineDensity_ae μ,lineDensity_ae σ] with x hx hy
  have hu := (stieltjes_hasDerivAt he hx).fun_sub (hy.const_mul C)
  simpa only [add_sub_cancel_left] using hu

theorem Controlled.differentiable (h : Controlled σ C f) (ha : σ ≪ volume) :
    ∀ᵐ x : ℝ, HasDerivAt f (deriv f x) x := by
  obtain ⟨_,_,_,_,hd⟩ := h.deriv_repr ha
  exact hd.mono fun _ h' => h'.differentiableAt.hasDerivAt

theorem Controlled.deriv_ae (h : Controlled σ C f) (ha : σ ≪ volume) :
    ∀ᵐ x : ℝ, |deriv f x| ≤ C * lineDensity σ x := by
  filter_upwards [lineDensity_ae σ,h.differentiable ha] with x hx hy
  exact h.deriv_bound hx hy

theorem Controlled.deriv_int (h : Controlled σ C f) (ha : σ ≪ volume) :
    Integrable (deriv f) volume := by
  refine ((density_integrable σ).const_mul C).mono' (measurable_deriv _).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using h.deriv_ae ha

theorem Controlled.integral_deriv (h : Controlled σ C f) (ha : σ ≪ volume) (hst : s ≤ t) :
    (∫ x in Ioc s t, deriv f x) = f t - f s := by
  obtain ⟨μ,hμ,hac,he,hd⟩ := h.deriv_repr ha
  have he' : deriv f =ᵐ[volume] fun x => lineDensity μ x - C*lineDensity σ x :=
    hd.mono fun _ h' => h'.deriv
  rw [integral_congr_ae (ae_restrict_of_ae he'), MeasureTheory.integral_sub
    (density_integrable μ).integrableOn ((density_integrable σ).const_mul C).integrableOn,
    integral_const_mul,density_integral hac measurableSet_Ioc,
    cdf_increment ha hst,he _ _ hst]
  ring

theorem primitive_exists (hm : Measurable g) (hi : Integrable g volume)
    (hp : 0 ≤ᵐ[volume] g) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≪ volume ∧
      (∀ s t : ℝ, s ≤ t → (∫ x in Ioc s t, g x) = lineCDF ν t - lineCDF ν s) ∧
      ∀ᵐ x : ℝ, DensityAt ν x (g x) := by
  let ν := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (g x))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hi.lintegral_lt_top.ne
  have hac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hr : g =ᵐ[volume] lineDensity ν := by
    filter_upwards [hp,Measure.rnDeriv_withDensity volume hm.ennreal_ofReal] with x hx he
    rw [lineDensity,show ν.rnDeriv volume x = ENNReal.ofReal (g x) from he,
      ENNReal.toReal_ofReal hx]
  refine ⟨ν,inferInstance,hac,fun s t hst => ?_,?_⟩
  · rw [integral_congr_ae (ae_restrict_of_ae hr),cdf_increment hac hst]
  filter_upwards [lineDensity_ae ν,hr] with x hd he
  rw [he]
  exact hd

end Directions.Kinetic
