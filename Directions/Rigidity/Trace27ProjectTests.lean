module

public import Directions.Rigidity.Trace27LayerWeight

/-!
# Indicators on translated intercept intervals and sharp projected mass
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
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

theorem test_shift (o : ℂ) (hj : MeasurableSet J) (hf : Fraction μ f)
    (hr : 0 ≤ r) (hp : Projects (μ.restrict A) (projection s) f (fun _ => r)) :
    (∫⁻ p in band o s J ∩ A, ENNReal.ofReal (f p) ∂μ) =
      ENNReal.ofReal r * μ (band o s J ∩ A) := by
  let D := (fun y => y - projection s o) ⁻¹' J
  have hd : MeasurableSet D := (measurable_id.sub measurable_const) hj
  have he := hp (D.indicator (fun _ => 1)) (measurable_const.indicator hd)
    ((integrable_const _).indicator hd)
  have hu : (fun p => D.indicator (fun _ => (1:ℝ)) (projection s p) * f p) =
      (band o s J).indicator f := by
    funext p
    by_cases h : projection s p ∈ D
    · rw [indicator_of_mem h,one_mul,indicator_of_mem (show p ∈ band o s J from h)]
    · rw [indicator_of_notMem h,zero_mul,indicator_of_notMem (show p ∉ band o s J from h)]
  rw [hu,integral_indicator (band_meas _ _ hj),Measure.restrict_restrict (band_meas _ _ hj),
    integral_mul_const,integral_indicator_const _ hd,smul_eq_mul,mul_one,
    Measure.real,Measure.map_apply (projection_meas s) hd,
    Measure.restrict_apply (projection_meas s hd),mul_comm] at he
  have hl : 0 ≤ᵐ[μ.restrict (band o s J ∩ A)] f :=
    ae_restrict_of_ae (hf.valid.mono fun _ h => h.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable.restrict hl,he,ENNReal.ofReal_mul hr,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

omit [IsFiniteMeasure μ] in
theorem vanish_off (hf : Fraction μ f) (hl : f ≤ᵐ[μ] mark A) :
    ∀ᵐ p ∂μ,p ∉ A → f p = 0 := by
  filter_upwards [hf.valid,hl] with p hv hpout hout
  have : mark A p = 0 := indicator_of_notMem hout _
  exact le_antisymm (hpout.trans this.le) hv.1

omit [IsFiniteMeasure μ] in
theorem only_in (hA : MeasurableSet A) (hf : Fraction μ f) (hl : f ≤ᵐ[μ] mark A)
    (S : Set ℂ) :
    (∫⁻ p in S, ENNReal.ofReal (f p) ∂μ) =
      ∫⁻ p in S ∩ A, ENNReal.ofReal (f p) ∂μ := by
  rw [inter_comm S A,← Measure.restrict_restrict hA,← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := S) (vanish_off hf hl)] with p h
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp,h hp,ENNReal.ofReal_zero]

theorem mark_in (μ : Measure ℂ) (hA : MeasurableSet A) (S : Set ℂ) :
    (∫⁻ p in S, ENNReal.ofReal (mark A p) ∂μ) = μ (S ∩ A) := by
  simp_rw [mark_weight]
  rw [lintegral_indicator hA]
  simp [Measure.restrict_apply hA,inter_comm]

end LayerBridge

end Trace
end Directions
