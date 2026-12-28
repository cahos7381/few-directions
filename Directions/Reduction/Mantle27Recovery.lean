module

public import Directions.Reduction.Mantle27Tested
public import Directions.Reduction.Mantle27Approx

/-!
# Exact recovery for two balanced real logarithmic potentials
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {ν σ η : Measure ℝ} [SFinite ν] [SFinite σ] [SFinite η]
    {g d e e₁ e₂ ρ : ℝ → ℝ}

/-- Both potential terms have zero charge. The density `g` is the relative
error under the cap `ν`. The smaller perturbation `d` can use a different
reference measure. -/
def extension (ν η : Measure ℝ) (g d e : ℝ → ℝ) (x : ℝ) :=
  2 * logPotential ν g x + logPotential η d x + e x

theorem extension_measurable (hg : Measurable g) (hd : Measurable d) (he : Measurable e) :
    Measurable (extension ν η g d e) :=
  (((logPotential_measurable ν hg).const_mul 2).add
    (logPotential_measurable η hd)).add he

theorem reciprocal_recovery
    (hg : Balanced ν g) (hd : Balanced η d)
    (he : ∀ x, HasDerivAt e (e₁ x) x)
    (he₁ : ∀ x, HasDerivAt e₁ (e₂ x) x) (he₂ : Continuous e₂)
    (ie : Integrable e) (ie₂ : Integrable e₂)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[volume] ρ)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ) :
    Recovery volume (extension ν η g d e) (fun x => g x * ρ x)
      (𝓝[>] 0) reciprocal (mollify (fun x => g x * ρ x)) (2 * profileMass)
      (2 * (profileMass * ∫ x, |g x| ∂σ) + (profileMass * ∫ x, |d x| ∂η) +
        (4 * (∫ x, ‖e x‖) + ∫ x, ‖e₂ x‖)) := by
  let u := extension ν η g d e
  let p := fun x => g x * ρ x
  have hm : Measurable p := hg.measurable.mul hρ
  have hi : Integrable p := (split_density hg.integrable hρ hn hν).1
  have ht (h : ℝ) (hh : 0 < h) :
      Tested h u (fun x => 2 * profileMass * mollify p h x)
        (2 * (profileMass * ∫ x, |g x| ∂σ) + (profileMass * ∫ x, |d x| ∂η) +
          (4 * (∫ x, ‖e x‖) + ∫ x, ‖e₂ x‖)) := by
    have h₀ := hg.tested_ac hh hρ hn hν
    have h₁ := ((h₀.add h₀).add (hd.tested hh)).add (tested_smooth hh he he₁ he₂ ie ie₂)
    have h₂ : (fun x => 2 * profileMass * mollify p h x) =
        (fun x => smear volume h p x + smear volume h p x) := by
      ext x
      unfold mollify
      rw [mul_assoc 2, mul_inv_cancel_left₀ profileMass_pos.ne',two_mul]
    rw [h₂]
    unfold u extension
    simpa only [two_mul,p,Pi.zero_apply,add_zero] using h₁
  refine ⟨Eventually.of_forall reciprocal_symm,Eventually.of_forall reciprocal_nonneg,
    ?_,?_,mollify_tendsto hm hi,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (ht h hh).valid
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mollify_integrable hh hm hi
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (ht h hh).bound

end Directions.Mantle
