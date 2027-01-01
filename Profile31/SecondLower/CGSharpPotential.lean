/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpHeights

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! The auxiliary concave function and its supporting lines. The
potential combines linear height with a small concave correction. -/

open Real

variable {x y W D C t δ : ℝ}

def phi (W x : ℝ) := (x+1)*(1+log W-log (x+1))

def potential (W D C x : ℝ) := x+phi W x / D+C

theorem tangent (W : ℝ) (hx : 0≤x) (hy : 0≤y) :
    phi W x ≤ phi W y+(x-y)*(log W-log (y+1)) := by
  have hx' : 0<x+1 := by positivity
  have hy' : 0<y+1 := by positivity
  have hu := log_le_sub_one_of_pos (show 0<(y+1)/(x+1) by positivity)
  rw [log_div hy'.ne' hx'.ne'] at hu
  field_simp at hu
  unfold phi
  linarith only [hu]

theorem phi_mono (hx : 0≤x) (hxy : x≤y) (hy : y+1≤W) : phi W x ≤ phi W y := by
  have hh := hx.trans hxy
  have hl := log_le_log (show 0<y+1 by positivity) hy
  apply (tangent W hx hh).trans
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hxy) (sub_nonneg.mpr hl))

theorem phi_nonneg (hx : 0≤x) (hy : x+1≤W) : 0≤phi W x := by
  have hl := log_le_log (show 0<x+1 by positivity) hy
  exact mul_nonneg (by positivity) (by linarith)

theorem phi_cap (hx : 0≤x) (hy : x+1≤W) : phi W x ≤ W := by
  have h := phi_mono hx (y:=W-1) (by linarith) (by linarith)
  unfold phi at *
  rw [sub_add_cancel] at h
  linarith only [h]

theorem potential_nonneg (hD : 0<D) (hC : 0≤C) (hx : 0≤x) (hy : x+1≤W) :
    0≤potential W D C x :=
  add_nonneg (add_nonneg hx (div_nonneg (phi_nonneg hx hy) hD.le)) hC

theorem potential_cap (hD : 0<D) (hx : 0≤x) (hy : x+1≤W) (C : ℝ) :
    potential W D C x ≤ x+W/D+C := by
  unfold potential
  gcongr
  exact phi_cap hx hy

theorem potential_shift (hD : 0<D) (hx : 0≤x) (hδ : 0≤δ) (C W : ℝ) :
    potential W D C (x+δ) ≤ potential W D C x+δ*(1+log W/D) := by
  have ht := tangent W (show 0≤x+δ by positivity) hx
  have hl := log_nonneg (show 1≤x+1 by linarith)
  unfold potential
  field_simp
  linarith only [ht,mul_nonneg hδ hl]

theorem tangent_sum {Z : Finset ℂ} {h : ℂ → ℝ}
    (hh : ∀ x∈Z, 0≤h x)
    (ht : 0≤t) (hu : t≤y) (hy : y+1≤W) :
    (∑ x∈Z, phi W (h x)) ≤
      (Z.card:ℝ)*phi W y+((∑ x∈Z,h x)-(Z.card:ℝ)*t)*(log W-log (t+1)) := by
  have h₁ := sum_le_sum (s:=Z) fun x hx => tangent W (hh x hx) ht
  rw [sum_add_distrib,←sum_mul,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₁
  exact h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (phi_mono ht hu hy) (Nat.cast_nonneg _)) _)

end Directions.Critical.ComplexGap.Sharp
