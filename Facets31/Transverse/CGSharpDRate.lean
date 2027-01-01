/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Uniform cancellation of the unit term, keeping all constants explicit. -/

open Real

variable {k e L l θ r : ℝ}

theorem pay_bound (hp : 0<L) (hl : 64≤log L) (hr : 1≤r)
    (ha : r^2≤L) (hθ : log L/2≤θ) (hθ' : θ≤log L) :
    roof L (log L)*(1+1/θ+4/θ^2)+r*(1+θ) ≤
      L*(1+1/θ+4/θ^2+5/(log L)^2) := by
  have hx : 0<log L := by linarith
  have ht : 0<θ := by linarith
  have hb : 0≤base L (log L) := by unfold base;positivity
  have he : 1+1/θ+4/θ^2≤2 := by
    field_simp
    nlinarith
  have hu := mul_le_mul_of_nonneg_left he hb
  have hv := (mul_le_mul_of_nonneg_left (add_le_add_right hθ' _) (by linarith : 0≤r)).trans
    (base_large hp hl ha)
  unfold roof
  unfold base at *
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv]

theorem rearrange (hk : 0≤k) (hl : 64≤l) (hr : 1≤r)
    (hθ : l/2≤θ) (hθ' : θ≤l)
    (h : k*(r*(1+θ)) ≤ e*L*(1+1/θ+4/θ^2+5/l^2)+k*(2*(1/l))) :
    k*(r*θ-16*r/l)≤e*L := by
  have hx : 0<l := by linarith
  have ht : 0<θ := by linarith
  have hp : 0<r := by linarith
  by_cases he : e*L≤k*(r*θ)
  · have hh := mul_le_mul_of_nonneg_right he (show 0≤1/θ+4/θ^2+5/l^2 by positivity)
    have hv : θ*(1/θ+4/θ^2+5/l^2)≤1+13/l := by
      have h₁ : 4/θ≤8/l := by field_simp;linarith
      have h₂ : θ*5/l^2≤5/l := by field_simp;linarith
      calc
        _ = 1+4/θ+θ*5/l^2 := by field_simp
        _ ≤ _ := by
          simp only [div_eq_mul_inv] at h₁ h₂ ⊢
          linarith only [h₁,h₂]
    have hu : 2*(1/l)≤3*r/l := by field_simp;linarith
    have hj := mul_le_mul_of_nonneg_left hv (show 0≤k*r by positivity)
    have hm := mul_le_mul_of_nonneg_left hu hk
    simp only [div_eq_mul_inv] at h hh hj hm ⊢
    linarith only [h,hh,hj,hm]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hk).trans (le_of_not_ge he)

theorem rate (hk : 0≤k) (he : 0≤e) (hp : 0<L) (hl : 64≤log L) (hr : 1≤r)
    (ha : r^2≤L) (hθ : log L/2≤θ) (hθ' : θ≤log L)
    (h : k*(r*(1+θ)) ≤ e*(roof L (log L)*(1+1/θ+4/θ^2)+r*(1+θ))+k*(2*(1/log L))) :
    k*(r*θ-16*r/log L)≤e*L := by
  apply rearrange hk hl hr hθ hθ'
  rw [mul_assoc e]
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pay_bound hp hl hr ha hθ hθ') he) _)

end Directions.Critical.ComplexGap.SharpD
