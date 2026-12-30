module

public import Directions.Reduction.Mantle27Comparison

/-!
# Strong approximation for an optimizer of real projected logarithmic energy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle
open scoped Classical Topology

theorem jamison_reciprocal_log {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    flux volume (reciprocal h) Real.log x = -(h⁻¹ * profile (x/h)) :=
  flux_log hh hx

theorem jamison_reciprocal_mollify {u : ℝ → ℝ} (hu : Measurable u) (hi : Integrable u) :
    Tendsto (fun h => ∫ x, |mollify u h x - u x|) (𝓝[>] 0) (𝓝 0) :=
  mollify_tendsto hu hi

variable {ν σ η : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ] [SFinite η]
    {f r v d e e₁ e₂ ρ : ℝ → ℝ} {B T : ℝ}

/-- A small mass defect and a small smooth error force proximity in variation. -/
theorem jamison_log_variation
    (ik : Integrable (Function.uncurry logPair) (ν.prod ν)) (iv : Integrable v ν)
    (hf : Fraction ν f) (hr : Fraction ν r)
    (ht : (∫ x, f x ∂ν) = ∫ x, r x ∂ν)
    (hb : ∀ᵐ y ∂ν, |y| ≤ T)
    (hmax : ∀ z : ℝ → ℝ, Transfer ν f (fun x => 1-f x) z →
      objective ν logPair v (fun x => f x + z x) ≤ objective ν logPair v f)
    (hm : ∀ᵐ x ∂ν, ‖marginal ν logPair v f x‖ ≤ B)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[volume] ρ)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ)
    (hd : Balanced η d)
    (he : ∀ x, HasDerivAt e (e₁ x) x)
    (he₁ : ∀ x, HasDerivAt e₁ (e₂ x) x) (he₂ : Continuous e₂)
    (ie : Integrable e) (ie₂ : Integrable e₂)
    (hp : ∀ᵐ x ∂ν, 2 * logPotential ν r x + v x = logPotential η d x + e x) :
    (2 * profileMass) * (∫ x, |f x - r x| ∂ν) ≤
      profileMass * (4 * σ.real univ + ∫ y, |d y| ∂η) +
        4 * (∫ x, ‖e x‖) + ∫ x, ‖e₂ x‖ :=
  log_optimum_variation ik iv hf hr ht hb hmax hm hρ hn hν hd he he₁ he₂ ie ie₂ hp

end Directions
