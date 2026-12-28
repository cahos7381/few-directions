module

public import Directions.Classification.Escape28Spread

/-!
# Quantitative triangulation from two remote direction windows
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Escape28

variable {P : Finset ℂ} {x y z u v w p : ℂ} {B q r δ : ℝ}

theorem angle_formula (hu : u ≠ 0) (hv : v ≠ 0) :
    2*|det u v| = dist (code u) (code v)*(‖u‖*‖v‖) := by
  have hi : (2 * I) * (det u v : ℂ) = conj u * v - u * conj v := by
    apply Complex.ext <;> simp [det]
    ring
  rw [dist_eq_norm,code,code,div_sub_div _ _ (by simpa using hu) (by simpa using hv),
    norm_div,norm_mul,norm_conj,norm_conj,div_mul_cancel₀ _ (by simp [hu,hv]),
    norm_sub_rev,← hi,norm_mul,norm_mul,norm_I,Complex.norm_two,mul_one,
    norm_real,Real.norm_eq_abs]

theorem triangulate (u v w : ℂ) :
    |det u v| * ‖w‖ ≤ |det u w| * ‖v‖ + |det v w| * ‖u‖ := by
  have he : (det u v : ℂ)*w = (det u w : ℂ)*v - (det v w : ℂ)*u := by
    apply Complex.ext <;> simp [det] <;> ring
  have hh := norm_sub_le ((det u w : ℂ)*v) ((det v w : ℂ)*u)
  rw [← he,norm_mul,norm_mul,norm_mul,norm_real,norm_real,norm_real] at hh
  exact hh

def direction (x y : ℂ) := ‖y-x‖⁻¹ • (y-x)

theorem direction_unit (he : x ≠ y) : ‖direction x y‖ = 1 := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he.symm)
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']

theorem direction_base (x y : ℂ) : det (direction x y) y = det (direction x y) x := by
  rw [← sub_eq_zero,← det_diff]
  simp only [direction,det,smul_re,smul_im,smul_eq_mul]
  ring

def farSide (P : Finset ℂ) (q : ℝ) (x y : ℂ) :=
  P.filter fun p => q < |det (direction x y) p - det (direction x y) x|

theorem remote_both (he : x ≠ y) (hp : p ∈ farSide P q x y) :
    q < ‖p-x‖ ∧ q < ‖p-y‖ := by
  have hh := (mem_filter.mp hp).2
  constructor
  · rw [← det_diff] at hh
    exact hh.trans_le (det_bound (direction_unit he) _)
  · rw [← direction_base x y,← det_diff] at hh
    exact hh.trans_le (det_bound (direction_unit he) _)

theorem base_det (he : x ≠ y) (hp : p ∈ farSide P q x y) :
    q*‖y-x‖ ≤ |det (p-x) (p-y)| := by
  have hh := (mem_filter.mp hp).2
  rw [← det_diff] at hh
  have h₁ : det (direction x y) (p-x) = ‖y-x‖⁻¹ * det (p-x) (p-y) := by
    simp only [direction,det,smul_re,smul_im,smul_eq_mul,sub_re,sub_im]
    ring
  rw [h₁,abs_mul,abs_inv,abs_norm] at hh
  rw [mul_comm]
  exact (lt_inv_mul_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he.symm))).mp hh |>.le

theorem anchor_error (hb : ∀ p ∈ P, ∀ z ∈ P, ‖p-z‖ ≤ B)
    (hx : x ∈ P) (hp : p ∈ P) (hz : z ∈ P)
    (hq : 0 < q) (hr : 0 < r) (hpx : q < ‖p-x‖) (hzx : q < ‖z-x‖)
    (h : dist (fan x p) (fan x z) ≤ 8*r/q) :
    q*|det (p-x) (z-p)| ≤ 4*r*B^2 := by
  have hi : det (p-x) (z-p) = det (p-x) (z-x) := by
    simp only [det,sub_im,sub_re]
    ring
  have ha := angle_formula (norm_pos_iff.mp (hq.trans hpx)) (norm_pos_iff.mp (hq.trans hzx))
  have he := mul_le_mul h (mul_le_mul (hb _ hp _ hx) (hb _ hz _ hx)
    (norm_nonneg _) ((norm_nonneg _).trans (hb _ hp _ hx))) (by positivity) (by positivity)
  unfold fan at he
  rw [← ha] at he
  rw [hi]
  rw [div_mul_eq_mul_div,le_div_iff₀ hq] at he
  linarith

theorem localize (hb : ∀ p ∈ P, ∀ z ∈ P, ‖p-z‖ ≤ B)
    (hx : x ∈ P) (hy : y ∈ P) (he : x ≠ y)
    (hp : p ∈ farSide P q x y) (hz : z ∈ farSide P q x y)
    (hq : 0 < q) (hr : 0 < r) (hfar : 32*r*B^3 ≤ δ*‖y-x‖*q^3)
    (h₁ : dist (fan x p) (fan x z) ≤ 8*r/q)
    (h₂ : dist (fan y p) (fan y z) ≤ 8*r/q) :
    ‖z-p‖ ≤ δ*q/4 := by
  have hp' := (mem_filter.mp hp).1
  have hz' := (mem_filter.mp hz).1
  obtain ⟨hpx,hpy⟩ := remote_both he hp
  obtain ⟨hzx,hzy⟩ := remote_both he hz
  have ha := anchor_error hb hx hp' hz' hq hr hpx hzx h₁
  have hc := anchor_error hb hy hp' hz' hq hr hpy hzy h₂
  have hd := triangulate (p-x) (p-y) (z-p)
  have hv := mul_le_mul_of_nonneg_right (base_det he hp) (norm_nonneg (z-p))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb _ hp' _ hx)
  have hw := norm_pos_iff.mpr (sub_ne_zero.mpr he.symm)
  apply le_of_mul_le_mul_left _ (show 0 < 4*q^2*‖y-x‖ by positivity)
  linarith only [hfar,mul_le_mul_of_nonneg_left (hv.trans hd) hq.le,
    mul_le_mul_of_nonneg_right ha hB, mul_le_mul_of_nonneg_right hc hB,
    mul_le_mul_of_nonneg_left (hb _ hp' _ hx) (show 0 ≤ q*|det (p-y) (z-p)| by positivity),
    mul_le_mul_of_nonneg_left (hb _ hp' _ hy) (show 0 ≤ q*|det (p-x) (z-p)| by positivity)]

end Directions.BandGap.Escape28
