module

public import Directions.Reduction.Trace27Samples

/-!
# Uniform sampling of shrinking slope-intercept squares
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {s h : ℝ}

def parameterArea : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

def square (s h : ℝ) := Ioo (s-h) (s+h) ×ˢ Ioo (-h) h

def sampleSpace := ENNReal.ofReal (1/4) • parameterArea.restrict (square 0 1)

def dilation (s h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (s+h*z.1,h*z.2)

theorem dilation_meas (s h : ℝ) : Measurable (dilation s h) := by
  unfold dilation
  fun_prop

theorem square_meas (s h : ℝ) : MeasurableSet (square s h) :=
  measurableSet_Ioo.prod measurableSet_Ioo

instance sample_probability : IsProbabilityMeasure sampleSpace := by
  constructor
  rw [sampleSpace,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    parameterArea,square,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem dilation_preimage (s : ℝ) (hh : 0 < h) :
    dilation s h ⁻¹' square s h = square 0 1 := by
  ext z
  change ((s-h < s+h*z.1 ∧ s+h*z.1 < s+h) ∧ (-h < h*z.2 ∧ h*z.2 < h)) ↔
    ((0-1 < z.1 ∧ z.1 < 0+1) ∧ (-1 < z.2 ∧ z.2 < 1))
  have he (t : ℝ) : -h < h*t ↔ -1 < t := by
    simpa using (mul_lt_mul_iff_right₀ hh : h*(-1) < h*t ↔ -1 < t)
  have he' (t : ℝ) : h*t < h ↔ t < 1 := by
    simpa using (mul_lt_mul_iff_right₀ hh : h*t < h*1 ↔ t < 1)
  rw [sub_eq_add_neg,add_lt_add_iff_left,add_lt_add_iff_left,he,he,he',he']
  norm_num

theorem dilation_area (s : ℝ) (hh : 0 < h) :
    parameterArea.map (dilation s h) =
      ENNReal.ofReal h⁻¹ • ENNReal.ofReal h⁻¹ • parameterArea := by
  let f := fun t : ℝ => h*t
  let g := fun t : ℝ => s+t
  have hf : Measurable f := measurable_const.mul measurable_id
  have hg : Measurable g := measurable_const.add measurable_id
  have h₁ : (volume:Measure ℝ).map f = ENNReal.ofReal h⁻¹ • volume := by
    simpa only [abs_of_pos (inv_pos.mpr hh)] using Real.map_volume_mul_left hh.ne'
  have h₂ : (volume:Measure ℝ).map (g ∘ f) = ENNReal.ofReal h⁻¹ • volume := by
    rw [← Measure.map_map hg hf,h₁,Measure.map_smul _ hg.aemeasurable]
    exact congrArg _ (measurePreserving_add_left volume s).map_eq
  change ((volume:Measure ℝ).prod volume).map (Prod.map (g ∘ f) f) = _
  rw [← Measure.map_prod_map _ _ (hg.comp hf) hf,h₁,h₂,
    Measure.prod_smul_left,Measure.prod_smul_right]
  rfl

theorem dilation_law (s : ℝ) (hh : 0 < h) :
    sampleSpace.map (dilation s h) =
      ENNReal.ofReal ((2*h)^2)⁻¹ • parameterArea.restrict (square s h) := by
  rw [sampleSpace,Measure.map_smul _ (dilation_meas _ _).aemeasurable,
    ← dilation_preimage s hh, ← Measure.restrict_map (dilation_meas _ _) (square_meas _ _),
    dilation_area s hh, Measure.restrict_smul,Measure.restrict_smul,smul_smul,smul_smul,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

theorem dilation_regular (s : ℝ) (hh : 0 < h) :
    QuasiMeasurePreserving (dilation s h) sampleSpace parameterArea := by
  refine ⟨(dilation_meas _ _).aemeasurable,?_⟩
  rw [dilation_law s hh]
  exact Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem dilation_inside (s : ℝ) (hh : 0 < h) :
    ∀ᵐ z ∂sampleSpace, dilation s h z ∈ square s h := by
  have hs : ∀ᵐ z ∂sampleSpace.map (dilation s h), z ∈ square s h := by
    rw [dilation_law s hh]
    exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (square_meas _ _))
  exact (ae_map_iff (dilation_meas _ _).aemeasurable (square_meas _ _)).mp hs

end Chord

end Trace
end Directions
