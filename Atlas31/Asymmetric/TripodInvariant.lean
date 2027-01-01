/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.TripodBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Tripod

open Complex

variable {q t u v a b c : ℝ} {x y z : ℂ}

theorem Valid.no_neg (h : Valid q t) : -(1:ℂ) ∉ shape q t := by
  intro hn
  rcases mem_shape.mp hn with he|⟨x,hx,a,ha,he⟩
  · exact neg_ne_zero.mpr one_ne_zero he
  have he' : (-1:ℝ) • (1:ℂ) = a • x := by rw [neg_one_smul,he]
  have hh := (axes_eq axes_one hx (by norm_num) he').2
  rcases mem_coeffs.mp ha with rfl|rfl|rfl|rfl <;> linarith [h.grow,h.scale,h.law]

theorem Valid.no_center (h : Valid q t) :
    ¬∃ o : ℂ, ∀ z ∈ shape q t, o+o-z ∈ shape q t := by
  rintro ⟨o,ho⟩
  let f : ℂ → ℂ := fun z => o+o-z
  have hi : Function.Injective f := by intro x y he; exact sub_right_inj.mp he
  have he : (shape q t).image f = shape q t := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact ho x hx
    rw [card_image_of_injective _ hi]
  have hs := h.sum
  rw [←he,sum_image hi.injOn] at hs
  change ∑ z ∈ shape q t, (o+o-z) = 0 at hs
  rw [sum_sub_distrib,h.sum,sub_zero,sum_const,h.card] at hs
  have h₀ : o = 0 := by
    rw [←two_nsmul,smul_smul] at hs
    exact (smul_eq_zero.mp hs).resolve_left (by decide)
  have hh := ho _ (shape_axis axes_one)
  rw [h₀,zero_add,zero_sub] at hh
  exact h.no_neg hh

theorem Valid.affine_zero (h : Valid q t) (h' : Valid u v) {F : PlaneMap}
    (he : (shape q t).image F = shape u v) : F 0 = 0 := by
  have hs := h'.sum
  rw [←he,sum_image F.injective.injOn] at hs
  have hh (x : ℂ) : F x = F.linear x + F 0 := affine_linear F x
  have ht : ∑ x ∈ shape q t, (F.linear x + F 0) = 0 :=
    (sum_congr rfl (fun x _ => (hh x).symm)).trans hs
  rw [sum_add_distrib,←map_sum,h.sum,map_zero,zero_add,sum_const,h.card] at ht
  exact (smul_eq_zero.mp ht).resolve_left (by decide)

theorem Valid.scale_eq (h : Valid q t) (ha : a ∈ coeffs q t) (hb : b ∈ coeffs q t)
    (hc : 1 < c) (he : c*a=b) : c=q := by
  have hp : 0 < q := by linarith [h.grow]
  have ht : 0 < t := by linarith [h.scale]
  have hc' : 0 < c := by linarith
  rcases mem_coeffs.mp ha with rfl|rfl|rfl|rfl
  · rw [mul_one] at he
    rcases mem_coeffs.mp hb with rfl|rfl|rfl|rfl <;> linarith [h.law]
  · have hg : a < b := he ▸ lt_mul_of_one_lt_left hp hc
    rcases mem_coeffs.mp hb with rfl|rfl|rfl|rfl <;> linarith [h.law,h.grow]
  · have hg : b < -t := by rw [←he,mul_neg]; exact neg_lt_neg (lt_mul_of_one_lt_left ht hc)
    rcases mem_coeffs.mp hb with rfl|rfl|rfl|rfl
    · linarith
    · linarith
    · linarith
    rw [mul_neg,neg_inj,mul_comm t] at he
    exact mul_right_cancel₀ ht.ne' he
  have hg : b < -(t*q) := by
    rw [←he,mul_neg]; exact neg_lt_neg (lt_mul_of_one_lt_left (mul_pos ht hp) hc)
  have hh := lt_mul_of_one_lt_right ht h.grow
  rcases mem_coeffs.mp hb with rfl|rfl|rfl|rfl <;> linarith

theorem Valid.ratio (h : Valid q t) (hx : x ∈ shape q t) (hn : x ≠ 0)
    (hc : 1 < c) (hy : c • x ∈ shape q t) : c=q := by
  have hc' : 0 < c := by linarith
  rcases mem_shape.mp hx with he|⟨z,hz,a,ha,rfl⟩
  · contradiction
  rcases mem_shape.mp hy with he|⟨w,hw,b,hb,he⟩
  · exact False.elim (smul_ne_zero hc'.ne' hn he)
  rw [smul_smul] at he
  exact h.scale_eq ha hb hc (axes_eq hz hw (mul_ne_zero hc'.ne' (h.coeff_nz ha)) he).2

theorem Valid.affine_ratio (h : Valid q t) (h' : Valid u v) {F : PlaneMap}
    (he : (shape q t).image F = shape u v) : q=u := by
  have h₀ : F 0 = 0 := h.affine_zero h' he
  have hi (x : ℂ) (hx : x ∈ shape q t) : F.linear x ∈ shape u v := by
    have hh : F x ∈ shape u v := he ▸ mem_image_of_mem F hx
    rwa [affine_linear F x,h₀,add_zero] at hh
  apply h'.ratio (hi _ (shape_axis axes_one)) (F.linear.map_ne_zero_iff.mpr one_ne_zero) h.grow
  rw [←map_smul]
  exact hi _ (shape_smul axes_one coeff_q)

end Tripod

end Directions.Critical
