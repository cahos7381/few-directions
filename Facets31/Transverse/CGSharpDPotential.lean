/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDOptimize

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! A quadratic logarithmic slope. Its integral has a closed form,
and provides a concave potential for every occupied class size. -/

open Real

variable {W θ t x y z : ℝ}

def gap (W t : ℝ) := log W - log t

def slope (W θ t : ℝ) := 1+gap W t/θ+2*(gap W t)^2/θ^2

def value (W θ t : ℝ) :=
  t*(1+(1+gap W t)/θ+2*((gap W t)^2+2*gap W t+2)/θ^2)

theorem value_deriv (W : ℝ) (hθ : 0<θ) (ht : 0<t) :
    HasDerivAt (value W θ) (slope W θ t) t := by
  have hz : HasDerivAt (gap W) (-(1/t)) t :=
    ((hasDerivAt_id' t).log ht.ne').const_sub (log W)
  have h₁ := ((hz.const_add 1).div_const θ).const_add 1
  have h₂ := (((((hz.pow 2).add (hz.const_mul 2)).add_const 2).const_mul 2).div_const (θ^2))
  convert (hasDerivAt_id' t).mul (h₁.add h₂) using 1
  · rfl
  unfold slope
  norm_num
  field_simp
  ring

theorem gap_nonneg (ht : 0<t) (hW : t≤W) : 0≤gap W t :=
  sub_nonneg.mpr (log_le_log ht hW)

theorem gap_anti (W : ℝ) (hx : 0<x) (he : x≤y) : gap W y ≤ gap W x :=
  sub_le_sub_left (log_le_log hx he) _

theorem slope_nonneg (hθ : 0<θ) (ht : 0<t) (hW : t≤W) : 0≤slope W θ t := by
  have hz := gap_nonneg ht hW
  unfold slope
  positivity

theorem slope_anti (hθ : 0<θ) (hx : 0<x) (he : x≤y) (hW : y≤W) :
    slope W θ y ≤ slope W θ x := by
  have hz := gap_nonneg (hx.trans_le he) hW
  have hu := gap_anti W hx he
  unfold slope
  gcongr

theorem slope_secant (hθ : 0<θ) (hx : 0<x) (he : x≤y) (hW : y≤W) :
    slope W θ y*(y-x) ≤ value W θ y-value W θ x ∧
    value W θ y-value W θ x ≤ slope W θ x*(y-x) := by
  rcases he.eq_or_lt with rfl|h
  · simp
  have hc : ContinuousOn (value W θ) (Set.Icc x y) := fun t ht =>
    (value_deriv _ hθ (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c,⟨hc₁,hc₂⟩,hs⟩ := exists_hasDerivAt_eq_slope (value W θ) (slope W θ)
    h hc (fun _ ht => value_deriv _ hθ (hx.trans ht.1))
  rw [←le_div_iff₀ (sub_pos.mpr h),←div_le_iff₀ (sub_pos.mpr h),←hs]
  exact ⟨slope_anti hθ (hx.trans hc₁) hc₂.le hW,slope_anti hθ hx hc₁.le (hc₂.le.trans hW)⟩

theorem tangent (hθ : 0<θ) (hx : 0<x) (hx' : x≤W) (hy : 0<y) (hy' : y≤W) :
    value W θ x ≤ value W θ y+slope W θ y*(x-y) := by
  rcases le_total x y with he|he
  · linarith only [(slope_secant hθ hx he hy').1]
  linarith only [(slope_secant hθ hy he hx').2]

theorem cost_lower (hθ : 0<θ) (ht : 0<t) (hW : t≤W) :
    slope W θ t*t ≤ value W θ t := by
  have hz := gap_nonneg ht hW
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  unfold slope
  gcongr <;> linarith

theorem value_nonneg (hθ : 0<θ) (ht : 0<t) (hW : t≤W) : 0≤value W θ t :=
  (mul_nonneg (slope_nonneg hθ ht hW) ht.le).trans (cost_lower hθ ht hW)

theorem value_cap (hθ : 0<θ) (ht : 0<t) (hW : t≤W) :
    value W θ t ≤ W*(1+1/θ+4/θ^2) := by
  have hu := (slope_secant hθ ht hW le_rfl).1
  have hv := mul_nonneg (slope_nonneg hθ (ht.trans_le hW) le_rfl) (sub_nonneg.mpr hW)
  have hh : value W θ W=W*(1+1/θ+4/θ^2) := by
    unfold value gap
    ring
  linarith only [hu,hv,hh]

theorem slope_upper (hθ : 0<θ) (ht : 0<t) (hW : t≤W)
    (hz : 2*gap W t≤θ) : slope W θ t ≤ 2 := by
  have hu := gap_nonneg ht hW
  unfold slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hz hu,mul_le_mul_of_nonneg_right hz hθ.le]

theorem slope_lower (hθ : 0<θ) (ht : 0<t) (hW : t≤W)
    (hz : 2*gap W t≤θ) : 1+θ ≤ slope W θ t*(1+θ-gap W t) := by
  have hu := gap_nonneg ht hW
  unfold slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (gap W t)),
    mul_nonneg hu hθ.le,sq_nonneg (gap W t)]

end Directions.Critical.ComplexGap.SharpD
