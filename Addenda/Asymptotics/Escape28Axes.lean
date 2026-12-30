module

public import Addenda.Asymptotics.Escape28View

/-!
# Probability normalization and line-nullity of the disk
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace Kinetic

theorem centre_value (s : ℝ) :
    Slab.value (row 0 s (intercept s 0)) 0 = π⁻¹*(1+s^2)⁻¹ := by
  have h₁ : intercept s (0:Plane) = 0 := by simp [intercept]
  have h₂ : widthSq 0 s 0 = 1 := by simp [widthSq]
  have hp : 0 < widthSq 0 s 0 := by rw [h₂]; norm_num
  have hc : centre 0 s 0 = 0 := by simp [centre]
  have hv : Slab.value (chord 1) 1 = 1/2 := by
    rw [chord_value (by constructor <;> norm_num) (by constructor <;> norm_num)]
    norm_num [G,pot,A,H]
  rw [h₁,row_eq hp,h₂,hc]
  have he := push_value (k := multiple 0 s 0) (b := 0-width 0 s 0) (chord 1)
    (row_normal hp).1.le 1
  rw [mul_one,zero_sub,add_neg_cancel,hv] at he
  rw [zero_sub,he]
  have hh := (row_normal hp).2.trans h₂
  change width 0 s 0*(2/π)*width 0 s 0*(1/2) = _
  field_simp
  linarith

instance probability : IsProbabilityMeasure (plane 0) := by
  have he : ((plane 0).map (slopeOf 0)).real univ = 1 := by
    rw [angular]
    simp_rw [show (0:Plane).1 = 0 from rfl,centre_value]
    rw [withDensity_real_apply_eq_integral (by fun_prop) (.of_forall fun _ _ =>
      ENNReal.ofReal_lt_top) MeasurableSet.univ.nullMeasurableSet,setIntegral_univ]
    simp_rw [show ∀ s : ℝ, (ENNReal.ofReal (π⁻¹*(1+s^2)⁻¹)).toReal = π⁻¹*(1+s^2)⁻¹ from
      fun _ => ENNReal.toReal_ofReal (by positivity)]
    rw [integral_const_mul,integral_univ_inv_one_add_sq,inv_mul_cancel₀ pi_ne_zero]
  rw [Measure.real,Measure.map_apply (slope_meas _) MeasurableSet.univ,preimage_univ] at he
  exact ⟨(ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    (he.trans ENNReal.toReal_one.symm)⟩

theorem axis_null (x : ℝ) : plane 0 (Prod.fst ⁻¹' {x}) = 0 := by
  apply planar_ac
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton x)]
  exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous (measure_singleton x)

theorem line_null (s b : ℝ) : plane 0 (intercept s ⁻¹' {b}) = 0 := by
  rw [← Measure.map_apply (intercept_measurable _) (measurableSet_singleton b)]
  have he := projection 0 s MeasurableSet.univ
  rw [projected,preimage_univ,Measure.restrict_univ] at he
  rw [he]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton b)

end Directions.BandGap.Escape28.Radial
