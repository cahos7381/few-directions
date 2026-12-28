module

public import Directions.Occupancy.Coordinates

/-!
# Distances between direction codes and transverse displacements
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


theorem det_diff (u x y : ℂ) : det u (x-y) = det u x - det u y := by
  simp only [det,sub_im,sub_re]
  ring

theorem det_bound (hu : ‖u‖ = 1) (z : ℂ) : |det u z| ≤ ‖z‖ := by
  have hi : (conj u * z).im = det u z := by simp [det]; ring
  rw [← hi]
  apply le_trans (abs_im_le_norm _)
  rw [norm_mul,norm_conj,hu,one_mul]

theorem det_code (hu : ‖u‖ = 1) (hz : z ≠ 0) :
    dist (code u) (code z) = 2 * |det u z| / ‖z‖ := by
  have hun : u ≠ 0 := by intro he; simp [he] at hu
  have hi : (2 * I) * (det u z : ℂ) = conj u * z - u * conj z := by
    apply Complex.ext <;> simp [det]
    ring
  rw [dist_eq_norm,code,code,div_sub_div _ _ (by simpa using hun) (by simpa using hz),
    norm_div, norm_mul, norm_conj, norm_conj, hu, one_mul, norm_sub_rev, ← hi,
    norm_mul, norm_mul, norm_I, Complex.norm_two, mul_one, norm_real, Real.norm_eq_abs]

theorem narrow (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hg : 0 < g) (hs : 0 ≤ s)
    (hwidth : 2 * w ≤ s * g) (hvert : |det u y - det u x| ≤ w)
    (hspan : g ≤ det v y - det v x) :
    dist (code u) (code (x-y)) ≤ s := by
  have hx : x ≠ y := fun e => by rw [e] at hspan; linarith
  have hlen : g ≤ ‖y-x‖ := by
    rw [← det_diff] at hspan
    exact hspan.trans ((le_abs_self _).trans (det_bound hv _))
  rw [code_sub_swap x y,det_code hu (sub_ne_zero.mpr hx.symm),
    div_le_iff₀ (hg.trans_le hlen),det_diff]
  exact (mul_le_mul_of_nonneg_left hvert (by norm_num : (0:ℝ) ≤ 2)).trans
    (hwidth.trans (mul_le_mul_of_nonneg_left hlen hs))

theorem height_of_label (hu : ‖u‖ = 1) (hxy : x ≠ y)
    (hclose : dist (code u) (code (x-y)) ≤ 2 * r) :
    |det u x - det u y| ≤ r * ‖x-y‖ := by
  rw [det_code hu (sub_ne_zero.mpr hxy),
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)),det_diff] at hclose
  linarith

theorem label_of_short_move (hxy : x ≠ y) (hzy : z ≠ y)
    (hclose : 2 * ‖z-x‖ ≤ r * ‖z-y‖) :
    dist (code (x-y)) (code (z-y)) ≤ r := by
  let u := ‖x-y‖⁻¹ • (x-y)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x-y‖⁻¹),
      inv_mul_cancel₀ hp.ne']
  have hu' : code u = code (x-y) := code_smul _ (by positivity)
  have hd : det u (z-y) = det u (z-x) := by
    have he : det u (x-y) = 0 :=
      (code_eq_iff_det (norm_ne_zero_iff.mp (by simp [hu])) (sub_ne_zero.mpr hxy)).mp hu'
    rw [det_diff] at he
    rw [det_diff,det_diff]
    linarith
  rw [← hu',det_code hu (sub_ne_zero.mpr hzy),
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzy)),hd]
  exact le_trans (mul_le_mul_of_nonneg_left (det_bound hu _) (by norm_num)) hclose

end BandGap

end Directions
