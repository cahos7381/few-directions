module

public import Addenda.Asymptotics.Escape28Density

/-!
# The ordinary linear slices of the disk are scaled quadratic chord measures
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {s a b r W d : ℝ} {X : Set ℝ}

theorem change_variable (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hr : r ≠ 0) (d : ℝ) :
    (∫⁻ x, f x) = ∫⁻ x, ENNReal.ofReal |r| * f (r*x+d) := by
  have hm : Measure.map (fun x : ℝ => r*x) volume = (ENNReal.ofReal |r|)⁻¹ • volume := by
    simpa only [smul_eq_mul,Module.finrank_self,pow_one,abs_inv,
      ENNReal.ofReal_inv_of_pos (abs_pos.mpr hr)] using Measure.map_addHaar_smul (volume : Measure ℝ) hr
  have hg : Measurable (fun x => f (x+d)) := hf.comp (by fun_prop)
  rw [lintegral_const_mul _ (show Measurable (fun x => f (r*x+d)) by fun_prop),
    ← lintegral_map hg (by fun_prop : Measurable (fun x => r*x)),hm,lintegral_smul_measure,
    smul_eq_mul,lintegral_add_right_eq_self,← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hr)) ENNReal.ofReal_ne_top,
    one_mul]

def widthSq (a s b : ℝ) := 1-(b+a)^2/(1+s^2)

def centre (a s b : ℝ) := -s*(b+a)/(1+s^2)

def width (a s b : ℝ) := √(widthSq a s b/(1+s^2))

theorem width_le (a s b : ℝ) : widthSq a s b ≤ 1 :=
  sub_le_self _ (by positivity)

theorem row_coord (a s b x : ℝ) :
    x^2+(b+s*x+a)^2 = 1-widthSq a s b+(1+s^2)*(x-centre a s b)^2 := by
  unfold widthSq centre
  field_simp
  ring

theorem row_normal (hW : 0 < widthSq a s b) :
    0 < width a s b ∧ (1+s^2)*(width a s b)^2 = widthSq a s b := by
  unfold width
  exact ⟨by positivity,by rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]⟩

theorem row_empty (hW : widthSq a s b ≤ 0) : row a s b = 0 := by
  ext X hx
  rw [row,withDensity_apply _ hx,FunLike.coe_zero,Pi.zero_apply]
  apply (lintegral_eq_zero_iff ((ink_meas _).comp
    (show Measurable (fun x : ℝ => (x,b+s*x)) by fun_prop))).mpr
  have hh : ∀ᵐ x : ℝ, x ≠ centre a s b := by
    simp [ae_iff]
  filter_upwards [hh.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
  have hp := mul_pos (by positivity : 0 < 1+s^2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  have he : ¬ x^2+(b+s*x+a)^2 ≤ 1 := by rw [row_coord]; linarith
  simp [ink,weight,he]

theorem row_weight (hW : 0 < widthSq a s b) (x : ℝ) (hx : x ≠ 0) :
    let r := width a s b
    let y := r*x+(centre a s b-r)
    ink a (y,b+s*y) =
      ENNReal.ofReal (2/π) * (Ioc (0:ℝ) 2).indicator
        (fun u => ENNReal.ofReal (density (widthSq a s b) u)) x := by
  intro r y
  have h₁ : y^2+(b+s*y+a)^2 = density (widthSq a s b) x := by
    rw [row_coord]
    have hh : y-centre a s b = r*(x-1) := by unfold y; ring
    rw [hh,mul_pow,← mul_assoc,(row_normal hW).2]
    unfold density
    ring
  have h₂ : density (widthSq a s b) x ≤ 1 ↔ x ∈ Ioc (0:ℝ) 2 := by
    have hh : density (widthSq a s b) x-1 = widthSq a s b*(x*(x-2)) := by unfold density; ring
    rw [← sub_nonpos,hh,← mul_zero (widthSq a s b),mul_le_mul_iff_right₀ hW,mem_Ioc,mul_zero]
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne (by nlinarith) (Ne.symm hx),by nlinarith⟩
    · rintro ⟨h,h'⟩
      exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr h')
  unfold ink weight
  simp only [h₁,h₂]
  by_cases h : x ∈ Ioc (0:ℝ) 2
  · rw [ite_eq_left h,indicator_of_mem h,ENNReal.ofReal_mul (by positivity)]
  · simp [h]

def multiple (a s b : ℝ) : NNReal := ⟨width a s b * (2/π),by unfold width; positivity⟩

theorem row_eq (hW : 0 < widthSq a s b) :
    row a s b = push (multiple a s b) (width a s b) (centre a s b-width a s b)
      (chord (widthSq a s b)) := by
  let r := width a s b
  let d := centre a s b-r
  have hr : 0 < r := (row_normal hW).1
  ext X hx
  rw [row,withDensity_apply _ hx,← lintegral_indicator hx]
  let f := X.indicator (fun x : ℝ => ink a (x,b+s*x))
  have hf : Measurable f := ((ink_meas _).comp (by fun_prop)).indicator hx
  rw [change_variable f hf hr.ne' d,push,smul_apply,ENNReal.smul_def,smul_eq_mul,
    Measure.map_apply (affine_measurable _ _) hx,chord,law,
    Measure.restrict_apply ((affine_measurable _ _) hx),weighted,
    withDensity_apply _ (((affine_measurable _ _) hx).inter measurableSet_Ioc),
    ← lintegral_indicator (((affine_measurable _ _) hx).inter measurableSet_Ioc),
    ← lintegral_const_mul _ ((show Measurable (fun x => ENNReal.ofReal
      (density (widthSq a s b) x)) by unfold density; fun_prop).indicator
      (((affine_measurable _ _) hx).inter measurableSet_Ioc))]
  have hh : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  refine lintegral_congr_ae (hh.mono fun x hx' => ?_)
  have he : (multiple a s b : ℝ≥0∞) = ENNReal.ofReal r * ENNReal.ofReal (2/π) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_mul hr.le
  rw [he,abs_of_pos hr]
  dsimp only [f]
  by_cases h₁ : r*x+d ∈ X
  · rw [indicator_of_mem h₁,row_weight hW _ hx']
    by_cases h₂ : x ∈ Ioc (0:ℝ) 2
    · rw [indicator_of_mem h₂,indicator_of_mem (show x ∈ _ ∩ Ioc (0:ℝ) 2 from ⟨h₁,h₂⟩),mul_assoc]
    · rw [indicator_of_notMem h₂,indicator_of_notMem (show x ∉ _ ∩ Ioc (0:ℝ) 2 from
        fun h => h₂ h.2),mul_zero,mul_zero,mul_zero]
  · rw [indicator_of_notMem h₁,indicator_of_notMem (show x ∉ _ ∩ Ioc (0:ℝ) 2 from
      fun h => h₁ h.1),mul_zero,mul_zero]

end Directions.BandGap.Escape28.Radial
