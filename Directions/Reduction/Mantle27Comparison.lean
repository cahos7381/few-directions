module

public import Directions.Reduction.Mantle27Recovery

/-!
# Total variation of an optimizer of the real logarithmic energy
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Kernel on a real projection. Mathlib's `Real.log` is even and is set to
zero at the origin, which has no effect for atomless reference measures. -/
def logPair (x y : ℝ) := Real.log (x-y)

theorem logPair_symm (x y : ℝ) : logPair x y = logPair y x := by
  unfold logPair
  rw [← Real.log_neg_eq_log (x-y),neg_sub]

variable {ν σ η : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ] [SFinite η]
    {f r v d e e₁ e₂ ρ : ℝ → ℝ} {B T : ℝ}

omit [SFinite η] in
theorem log_marginal_extension
    (ik : Integrable (Function.uncurry logPair) (ν.prod ν))
    (hf : Fraction ν f) (hr : Fraction ν r)
    (he : ∀ᵐ x ∂ν, 2 * logPotential ν r x + v x = logPotential η d x + e x) :
    marginal ν logPair v f =ᵐ[ν] extension ν η (fun x => f x - r x) d e := by
  filter_upwards [(integrable_weight ik hf.box).prod_right_ae,
    (integrable_weight ik hr.box).prod_right_ae,he] with x hx hy h
  have h₀ : logPotential ν (fun y => f y - r y) x =
      logPotential ν f x - logPotential ν r x := by
    unfold logPotential
    simp_rw [mul_sub]
    exact integral_sub hx hy
  change 2 * logPotential ν f x + v x =
    2 * logPotential ν (fun y => f y - r y) x + logPotential η d x + e x
  rw [h₀]
  linarith only [h]

theorem fractions_on_residual (hf : Fraction ν f) (hr : Fraction ν r) (hσ : σ ≤ ν) :
    (∫ x, |f x - r x| ∂σ) ≤ σ.real univ := by
  have h₀ : ∀ᵐ x ∂σ, |f x - r x| ≤ 1 := by
    apply (Measure.absolutelyContinuous_of_le hσ).ae_le
    filter_upwards [hf.valid,hr.valid] with x hx hy
    exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  have hi := ((hf.integrable.sub' hr.integrable).mono_measure hσ).abs
  have h₁ := integral_mono_ae hi (integrable_const (1:ℝ)) h₀
  simpa only [integral_const,smul_eq_mul,mul_one] using h₁

theorem balanced_difference (hf : Fraction ν f) (hr : Fraction ν r)
    (ht : (∫ x, f x ∂ν) = ∫ x, r x ∂ν)
    (hb : ∀ᵐ y ∂ν, |y| ≤ T) : Balanced ν (fun x => f x - r x) := by
  apply balanced_of_bounded (B := T) (hf.measurable.sub hr.measurable)
    (hf.integrable.sub' hr.integrable)
  · simp only [Pi.sub_apply]
    rw [integral_sub hf.integrable hr.integrable,ht,sub_self]
  exact hb.mono fun _ hy _ => hy

/-- Strong comparison with an arbitrary feasible target `r`. The interaction kernel
is logarithmic on the real line. A smooth error and a small signed charge express
the discrepancy of the external field from the target field. -/
theorem log_optimum_variation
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
        4 * (∫ x, ‖e x‖) + ∫ x, ‖e₂ x‖ := by
  have hg := balanced_difference hf hr ht hb
  have h₀ := log_marginal_extension ik hf hr hp
  have h₁ := extension_measurable (ν := ν) (η := η) hg.measurable hd.measurable
    (continuous_iff_continuousAt.mpr fun x => (he x).continuousAt).measurable
  have h₂ : ∀ᵐ x ∂ν, ‖extension ν η (fun y => f y - r y) d e x‖ ≤ B := by
    filter_upwards [h₀,hm] with x hx hx'
    rwa [← hx]
  have H := reciprocal_recovery hg hd he he₁ he₂ ie ie₂ hρ hn hν
  have hh := optimum_variation_bound ik logPair_symm iv hf hr hmax h₀ h₁ h₂ hρ hn hν
    (mul_nonneg zero_le_two profileMass_pos.le) H
  have hσ : σ ≤ ν := by
    rw [hν]
    exact Measure.le_add_left le_rfl
  have h₃ := mul_le_mul_of_nonneg_left (fractions_on_residual hf hr hσ) profileMass_pos.le
  linarith only [hh,h₃]

end Directions.Mantle
