module

public import Directions.Rigidity.Trace27AngleMasks

/-!
# Extension of the angular row pairing in its second variable
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}

variable {η : Measure (ℂ × ℂ)} [IsFiniteMeasure η]

def rowMeasure (μ : Measure ℂ) (C : ℝ) (R : (ℂ → ℝ) → ℂ → ℝ) (f : ℂ → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (response C R f x))

omit [IsFiniteMeasure μ] in
theorem response_nonneg (hd : AngularData μ s C 𝒜 R) (hf : Fraction μ f) :
    ∀ᵐ x ∂μ, 0 ≤ response C R f x := by
  have hC := (hd.view.bounded 1 one_pos).1.positive
  exact (hd.means f hf).fraction.valid.mono fun _ h => mul_nonneg hC.le h.1

omit [IsFiniteMeasure μ] in
theorem rowPair_nonneg (hd : AngularData μ s C 𝒜 R) (hf : Fraction μ f)
    (hg : Fraction μ g) : 0 ≤ rowPair μ C R f g := by
  apply integral_nonneg_of_ae
  filter_upwards [response_nonneg hd hf,hg.valid] with x h h'
  exact mul_nonneg h h'.1

theorem rowMeasure_integral (hd : AngularData μ s C 𝒜 R)
    (hf : Fraction μ f) (hg : Fraction μ g) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂rowMeasure μ C R f) = ENNReal.ofReal (rowPair μ C R f g) := by
  have h := (hd.means f hf).fraction
  have hm : Measurable (response C R f) := measurable_const.mul h.measurable
  have hi : Integrable (response C R f) μ := h.integrable.const_mul C
  have hj := hi.mul_bdd (c := 1) hg.measurable.aestronglyMeasurable
    (hg.valid.mono fun _ h' => by rw [Real.norm_eq_abs,abs_of_nonneg h'.1]; exact h'.2)
  have hp : 0 ≤ᵐ[μ] fun x => response C R f x * g x := by
    filter_upwards [response_nonneg hd hf,hg.valid] with x h h'
    exact mul_nonneg h h'.1
  rw [rowPair,ofReal_integral_eq_lintegral_ofReal hj hp,rowMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg.measurable.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [response_nonneg hd hf] with x hx
  exact (ENNReal.ofReal_mul hx).symm

theorem mark_weight (S : Set ℂ) (x : ℂ) :
    ENNReal.ofReal (mark S x) = S.indicator (1 : ℂ → ENNReal) x := by
  by_cases h : x ∈ S <;> simp [mark,h]

theorem rowMeasure_apply (hd : AngularData μ s C 𝒜 R) (hf : Fraction μ f)
    (hT : MeasurableSet T) :
    rowMeasure μ C R f T = ENNReal.ofReal (rowPair μ C R f (mark T)) := by
  rw [← rowMeasure_integral hd hf (fraction_mark hT)]
  simp_rw [mark_weight]
  rw [lintegral_indicator hT]
  simp

theorem rowMeasure_finite (hd : AngularData μ s C 𝒜 R) (hf : Fraction μ f) :
    IsFiniteMeasure (rowMeasure μ C R f) := by
  exact ⟨by rw [rowMeasure_apply hd hf MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem marked_rowMeasure (hd : AngularData μ s C 𝒜 R)
    (he : Marked μ C R η) (hS : S ∈ planeMasks) :
    readSnd η S = rowMeasure μ C R (mark S) := by
  apply masks_ext
  intro T hT
  rw [readSnd_apply _ _ (mask_meas hT),
    rowMeasure_apply hd (fraction_mark (mask_meas hS)) (mask_meas hT),← he S hS T hT]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end LayerBridge

end Trace
end Directions
