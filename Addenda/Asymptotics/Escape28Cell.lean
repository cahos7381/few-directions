module

public import Addenda.Asymptotics.Escape28Fan

/-!
# A uniform area estimate for a rectangle in the two intercepts
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {a l r s w u v : ℝ} {p q : Plane}

def coordinates (l r : ℝ) (p : Plane) := (intercept l p,intercept r p)

theorem coords_meas (l r : ℝ) : Measurable (coordinates l r) :=
  (intercept_measurable _).prodMk (intercept_measurable _)

theorem coords_change (hl : l < r) (f : Plane → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (coordinates l r p)) = ENNReal.ofReal (r-l)⁻¹ * ∫⁻ p, f p := by
  have hd : l-r ≠ 0 := sub_ne_zero.mpr hl.ne
  rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod (fun p => f (coordinates l r p))
    ((hf.comp (coords_meas l r)).aemeasurable)]
  have he (x : ℝ) :
      (∫⁻ y, f (coordinates l r (x,y))) = ∫⁻ b, f (b,(l-r)*x+b) := by
    rw [← lintegral_add_right_eq_self (fun y : ℝ => f (coordinates l r (x,y))) (l*x)]
    apply lintegral_congr
    intro b
    have hh : coordinates l r (x,b+l*x) = (b,(l-r)*x+b) := by
      unfold coordinates intercept
      dsimp
      congr 1 <;> ring
    rw [hh]
  simp_rw [he]
  have hg : Measurable (Function.uncurry (fun x b => f (b,(l-r)*x+b))) :=
    hf.comp (show Measurable (fun z : Plane => (z.2,(l-r)*z.1+z.2)) by fun_prop)
  rw [lintegral_lintegral_swap hg.aemeasurable,lintegral_prod _ hf.aemeasurable,
    ← lintegral_const_mul _ (Measurable.lintegral_prod_right (f := fun x y : ℝ => f (x,y)) hf)]
  apply lintegral_congr
  intro b
  have hm : Measurable (fun x : ℝ => f (b,x)) :=
    hf.comp (show Measurable (fun x : ℝ => (b,x)) by fun_prop)
  rw [change_variable _ hm hd b,lintegral_const_mul _
    (show Measurable (fun x : ℝ => f (b,(l-r)*x+b)) from hf.comp (by fun_prop)),
    abs_of_neg (sub_neg.mpr hl),neg_sub,ENNReal.ofReal_inv_of_pos (sub_pos.mpr hl),
    ← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hl))
      ENNReal.ofReal_ne_top,one_mul]

theorem coords_area (hl : l < r) {X : Set Plane} (hx : MeasurableSet X) :
    volume (coordinates l r ⁻¹' X) = ENNReal.ofReal (r-l)⁻¹ * volume X := by
  have he := coords_change hl (X.indicator (fun _ => 1)) (measurable_const.indicator hx)
  have hu (p : Plane) : X.indicator (fun _ => (1:ℝ≥0∞)) (coordinates l r p) =
      (coordinates l r ⁻¹' X).indicator (fun _ => 1) p := by
    by_cases h : coordinates l r p ∈ X
    · rw [indicator_of_mem h,indicator_of_mem (show p ∈ coordinates l r ⁻¹' X from h)]
    rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ coordinates l r ⁻¹' X from h)]
  simp_rw [hu] at he
  rwa [lintegral_indicator ((coords_meas _ _) hx),lintegral_indicator hx,
    setLIntegral_const,setLIntegral_const,one_mul,one_mul] at he

theorem cell_cap (hl : l < r) (hu : 0 < u) (hv : 0 < v) (a x y : ℝ) :
    (plane a).real (coordinates l r ⁻¹' (Ioc x (x+u) ×ˢ Ioc y (y+v))) ≤
      2/π*((r-l)⁻¹*(u*v)) := by
  let X := Ioc x (x+u) ×ˢ Ioc y (y+v)
  have ht := disk_le a (coordinates l r ⁻¹' X)
  rw [smul_apply,smul_eq_mul,coords_area hl (measurableSet_Ioc.prod measurableSet_Ioc)] at ht
  have he : volume X = ENNReal.ofReal u * ENNReal.ofReal v := by
    rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc,
      add_sub_cancel_left,add_sub_cancel_left]
  rw [he] at ht
  have hh := ENNReal.toReal_mono (by finiteness) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/π),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hl.le)),
    ENNReal.toReal_ofReal hu.le,ENNReal.toReal_ofReal hv.le] at hh
  exact hh

end Directions.BandGap.Escape28.Radial
