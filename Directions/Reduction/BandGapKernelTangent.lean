module

public import Directions.Reduction.BandGapKernelBasic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Directional limits of the angular convolution
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

/-- A direction approached along actual secants in a subset of the plane. -/
def SecantLimit (S : Set ℂ) (p e : ℂ) : Prop :=
  ∃ x : ℕ → ℂ, (∀ n, x n ∈ S) ∧ (∀ n, x n ≠ p) ∧
    Tendsto x atTop (𝓝 p) ∧ Tendsto (fun n => code (x n - p)) atTop (𝓝 e)

/-- At least two limiting directions of secants at a point. -/
def TwoLimits (S : Set ℂ) (p : ℂ) : Prop :=
  ∃ e f : ℂ, e ≠ f ∧ SecantLimit S p e ∧ SecantLimit S p f

/-- Angular first moment, with the origin of directions at the observation point. -/
def angleMean (μ : Measure ℂ) (p : ℂ) : ℂ := ∫ z, code (p-z) ∂μ

/-- Convolution with the odd kernel. -/
def spinMean (μ : Measure ℂ) (p : ℂ) : ℂ := ∫ z, spin (p-z) ∂μ

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {B : ℝ}

theorem spin_integrable (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B) (p : ℂ) :
    Integrable (fun z => spin (p-z)) μ := by
  refine Integrable.of_bound (spin_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (‖p‖ + B) ?_
  filter_upwards [hb] with z hz
  rw [spin_norm]
  exact (norm_sub_le _ _).trans (by gcongr)

theorem angle_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (p : ℂ) :
    Integrable (fun z => code (p-z)) μ :=
  Integrable.of_bound (code_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    1 (Eventually.of_forall fun z => code_bound (p-z))

theorem angle_square_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (p : ℂ) :
    Integrable (fun z => code (p-z) * code (p-z)) μ := by
  have hm : Measurable (fun z => code (p-z)) :=
    code_measurable.comp (measurable_const.sub measurable_id)
  refine Integrable.of_bound (hm.mul hm).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  simpa using mul_le_mul (code_bound (p-z)) (code_bound (p-z)) (norm_nonneg _) zero_le_one

variable [NullSingletonClass μ]

theorem spin_directional {p e : ℂ} {x : ℕ → ℂ}
    (hx : ∀ n, x n ≠ p) (hp : Tendsto x atTop (𝓝 p))
    (he : Tendsto (fun n => code (x n - p)) atTop (𝓝 e)) :
    Tendsto (fun n => ∫ z, (spin (x n-z) - spin (p-z)) / conj (x n-p) ∂μ)
      atTop (𝓝 (e * (angleMean μ p + angleMean μ p) -
        ∫ z, code (p-z) * code (p-z) ∂μ)) := by
  have hi := angle_integrable μ p
  have hai : Integrable (fun z => code (p-z) + code (p-z)) μ := hi.add hi
  unfold angleMean
  rw [← integral_add hi hi, ← integral_const_mul,
    ← integral_sub (hai.const_mul e) (angle_square_integrable μ p)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 3) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall (spin_secant_bound (hx n))) ?_
  · exact (((spin_cont.comp (continuous_const.sub continuous_id)).sub
      (spin_cont.comp (continuous_const.sub continuous_id))).div_const _).aestronglyMeasurable
  filter_upwards [μ.ae_ne p] with z hz
  have hc : Tendsto (fun n => code (x n-z)) atTop (𝓝 (code (p-z))) :=
    (code_cont (sub_ne_zero.mpr hz.symm)).tendsto.comp (hp.sub_const z)
  refine Tendsto.congr' ?_ ((he.mul (hc.add tendsto_const_nhds)).sub (hc.mul tendsto_const_nhds))
  exact Eventually.of_forall fun n => (spin_secant (hx n) z).symm

end BandGap

end Directions
