/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropAxes
/-!
# Exact field of each point in the original affine chart
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona
variable {t q : ℕ} {P : Finset ℂ} {x y z w : ℂ} {K : IntermediateField ℚ ℝ} {F : PlaneMap}

theorem solve_point {a b : ℝ} (hx : PointOver K x) (hy : PointOver K y)
    (hd : det y x ≠ 0) (hz : PointOver K (a • x + b • y)) : a ∈ K ∧ b ∈ K := by
  have ha : det y (a • x + b • y) = a * det y x := by
    simp [det,real_smul]
    ring
  have hb : det (a • x + b • y) x = b * det y x := by
    simp [det,real_smul]
    ring
  have ha' := K.div_mem (hy.det_mem hz) (hy.det_mem hx)
  have hb' := K.div_mem (hz.det_mem hx) (hy.det_mem hx)
  rw [ha,mul_div_cancel_right₀ _ hd] at ha'
  rw [hb,mul_div_cancel_right₀ _ hd] at hb'
  exact ⟨ha',hb'⟩

theorem det_chart (F : PlaneMap) (hx : x ≠ 0) (hw : w.im ≠ 0) :
    det (F.linear (x*w)) (F.linear x) ≠ 0 := by
  have hw₀ : w ≠ 0 := by rintro rfl;exact hw rfl
  have h₁ : F.linear (x*w) ≠ 0 := by simpa using mul_ne_zero hx hw₀
  have h₂ : F.linear x ≠ 0 := by simpa using hx
  intro he
  obtain ⟨r,hr⟩ := (code_eq_iff h₁ h₂).mp ((code_eq_iff_det h₁ h₂).mpr he)
  rw [←map_smul,F.linear.injective.eq_iff,real_smul,mul_comm (r:ℂ)] at hr
  exact hw (by rw [←mul_left_cancel₀ hx hr];rfl)

theorem Full.chart_points (h : Full P K q t F)
    (hp : ∀ p∈P, PointOver K p) (hx : x∈P.image F) (hw : IsPrimitiveRoot w t) :
    PointOver K (F.symm 0) ∧ PointOver K (F.symm.linear x) ∧
      PointOver K (F.symm.linear (x*w)) := by
  have h₀ : 0<t := by have := h.large;omega
  have hx' : ∀ y∈P.image F, PointOver K (F.symm y) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    simpa using hp a ha
  have hn : -x∈P.image F := by
    simpa using h.periodic (-1) ((mem_roots h₀).mpr h.even.neg_one_pow) _ hx
  have hc : PointOver K (F.symm 0) := by
    have hhalf : (1/2:ℝ) ∈ K := K.div_mem K.one_mem (by norm_num)
    have hs := point_add (point_smul hhalf (hx' x hx)) (point_smul hhalf (hx' _ hn))
    rw [←affine_comb F.symm x (-x) (show (1/2:ℝ)+1/2 = 1 by norm_num),
      smul_neg,add_neg_cancel] at hs
    exact hs
  refine ⟨hc,point_linear hc (hx' _ hx),point_linear hc (hx' _ ?_)⟩
  rw [mul_comm]
  exact h.periodic _ ((mem_roots h₀).mpr hw.pow_eq_one) _ hx

variable [FiniteDimensional ℚ K]

theorem Full.real_part (h : Full P K q t F) (hp : Over K P)
    (hx : x ∈ P.image F) (hw : IsPrimitiveRoot w t) : w.re ∈ K := by
  have hr : 2*w.re ∈ K := h.trace_field hp hx hw ▸
    IntermediateField.mem_adjoin_simple_self ℚ (2*w.re)
  have he := K.div_mem hr (show (2:ℝ)∈K by norm_num)
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at he

theorem Full.include_cyclo (h : Full P K q t F)
    (hp : ∀ p∈P, PointOver K p) (hx : x∈P.image F) (hw : IsPrimitiveRoot w t)
    (hz : z∈cyclo w) : PointOver K (F.symm (x*z)) := by
  have ht : 0 < t := by have := h.large;omega
  obtain ⟨a,ha,b,hb,rfl⟩ := cyclo_span (roots_unit ht ((mem_roots ht).mpr hw.pow_eq_one))
    (h.real_part (of_coordinates hp) hx hw) hz
  obtain ⟨hc,hu,hv⟩ := h.chart_points hp hx hw
  rw [affine_linear,map_linear_sum]
  exact point_add (point_add (point_smul ha hu) (point_smul hb hv)) hc

theorem Full.point_iff (h : Full P K q t F)
    (hp : ∀ p∈P, PointOver K p) (hx : x∈P.image F) (hw : IsPrimitiveRoot w t) :
    PointOver K (F.symm (x*z)) ↔ z∈cyclo w := by
  refine ⟨fun hz => ?_,h.include_cyclo hp hx hw⟩
  obtain ⟨hc,hu,hv⟩ := h.chart_points hp hx hw
  have hwi := primitive_im (by have := h.large;omega) hw
  let b := z.im / w.im
  let a := z.re-b*w.re
  have he : z=(a:ℂ)+(b:ℂ)*w := by
    apply Complex.ext
    · simp [a]
    simp [b,div_mul_cancel₀ _ hwi]
  have hl := point_linear hc hz
  rw [he,map_linear_sum] at hl
  have ⟨ha,hb⟩ := solve_point hu hv (det_chart F.symm (unit_ne (h.unit _ hx)) hwi) hl
  have hm := h.cyclo_contains (of_coordinates hp) hx hw
  rw [he]
  exact (cyclo w).add_mem (hm ha) ((cyclo w).mul_mem (hm hb) (mem_cyclo w))

end Directions.BandGap.Lift.Drop
