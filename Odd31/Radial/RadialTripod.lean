/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialSpike

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! On the three tripods the signed profile alone identifies each radius.
The golden tripod demonstrates why one cannot always drop the signs. -/

open Tripod ShortAsym Complex

variable {q t a b : ℝ}

theorem tripod_balanced (h : Tripod.Valid q t) : Balanced (shape q t) 0 := by
  obtain ⟨o,ho,_⟩ := center h.critical
  have hh := ho.image (spin 1)
  rw [spin_shape] at hh
  have he := hh.unique ho
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  simp [spin] at hx hy
  have hz : o = 0 := by apply Complex.ext <;> simp <;> linarith
  rwa [hz] at ho

theorem tripod_coeff (h : Tripod.Valid q t) (ha : a ∈ coeffs q t) (hb : b ∈ coeffs q t)
    (he : Agree (shape q t) 0 (a • (1:ℂ)) (b • (1:ℂ))) : a=b := by
  let c := b/a
  have hc : c≠0 := div_ne_zero (h.coeff_nz hb) (h.coeff_nz ha)
  have hf : Agree (shape q t) 0 1 (c • (1:ℂ)) := by
    simpa only [c,smul_smul,inv_mul_cancel₀ (h.coeff_nz ha),one_smul,inv_mul_eq_div]
      using he.smul a⁻¹
  have hh : c ∈ coeffs q t := by
    apply coeff_of_axis hc
    simpa only [one_smul] using (hf.scale 1).mp (by rw [one_smul];exact shape_axis axes_one)
  have hv : -(t*q) ∈ coeffs q t := mem_coeffs.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hm := (hf.scale (-(t*q))).mp (shape_smul axes_one hv)
  rw [smul_smul] at hm
  have hu := h.max_coeff (coeff_of_axis (mul_ne_zero (h.coeff_nz hv) hc) hm)
  have ht := zero_lt_one.trans h.scale
  have hq := zero_lt_one.trans h.grow
  have hp := mul_pos ht hq
  rw [abs_mul,abs_neg,abs_of_pos hp] at hu
  have h₁ : |c| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rwa [mul_one]
  have hc' : c=1 := by
    rcases mem_coeffs.mp hh with hh|hh|hh|hh <;> rw [hh] at h₁
    · exact hh
    · rw [abs_of_pos hq] at h₁
      exact (h.grow.not_ge h₁).elim
    · rw [abs_neg,abs_of_pos ht] at h₁
      exact (h.scale.not_ge h₁).elim
    rw [abs_neg,abs_of_pos hp] at h₁
    exact ((one_lt_mul_of_lt_of_le h.scale h.grow.le).not_ge h₁).elim
  exact ((div_eq_one_iff_eq (h.coeff_nz ha)).mp hc').symm

theorem tripod (h : Tripod.Valid q t) : Separates (shape q t) := by
  apply reduce (Q := (coeffs q t).image (fun a => a • (1:ℂ))) (tripod_balanced h)
  · intro x hx hn
    obtain ⟨u,hu,a,ha,rfl⟩ := (mem_shape.mp hx).resolve_left hn
    exact ⟨_,mem_image_of_mem _ ha,(orbit_base q t a hu).symm⟩
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [tripod_coeff h hu hv he]

theorem even_moments_fail :
    ∃ P : Finset ℂ, Critical P ∧ P.card = 13 ∧ Balanced P 0 ∧
      ∃ x ∈ P, -x ∈ P ∧ pointOrbit P x ≠ pointOrbit P (-x) ∧
        ∀ j : ℕ, (∑ y ∈ P, det x y ^ (2*j)) = ∑ y ∈ P, det (-x) y ^ (2*j) := by
  have h := golden.2.2
  have hp : g ∈ coeffs g g := mem_coeffs.mpr (Or.inr (Or.inl rfl))
  have hn : -g ∈ coeffs g g := mem_coeffs.mpr (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨_,h.critical,h.card,tripod_balanced h,g • (1:ℂ),shape_smul axes_one hp,?_,?_,?_⟩
  · rw [←neg_smul]
    exact shape_smul axes_one hn
  · rw [←neg_smul]
    intro h'
    linarith [h.orbit_inj hp hn h',g_pos]
  intro j
  exact sum_congr rfl fun y _ => by rw [det_neg_left,Even.neg_pow (even_two_mul j)]

end Radial

end Directions.Critical
