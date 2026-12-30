module

public import Addenda.Results.RadiusLarge

/-!
# All endpoint pairs from a translated vertex and a rational observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

def Regular (j : ℚ) := (j:ℂ) ≠ 0 ∧ ‖(j:ℂ)‖ ≠ 1

theorem Regular.left (J : Regular j) : -(j:ℂ) ≠ 0 := neg_ne_zero.mpr J.1

theorem Regular.out (J : Regular j) : ‖-(j:ℂ)‖ ≠ 1 := by rw [norm_neg];exact J.2

theorem Regular.real (j : ℚ) : conj (-(j:ℂ)) = -(j:ℂ) := by simp

theorem Regular.val (hj : j ≠ 0) (hj' : j^2 ≠ 1) : Regular j := by
  refine ⟨by exact_mod_cast hj,fun h => hj' ?_⟩
  have he := unit_conj h
  rw [map_ratCast,←sq] at he
  exact_mod_cast he

theorem Regular.flip (J : Regular j) : Regular (-j) := by
  simp only [Regular,Rat.cast_neg,neg_ne_zero,norm_neg];exact J

theorem High.out (H : High z l) (hz : ‖z‖ = 1) : ‖1+z‖ ≠ 1 := by
  intro h
  have he := unit_conj h
  rw [map_add,map_one] at he
  apply H.ne (show 0 < 3 by decide) (by decide)
  linear_combination (z-1)*z*he - (z^2-1)*unit_conj hz

theorem High.nonzero (H : High z l) (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) :
    x+1+z ≠ 0 := by
  rw [add_assoc]
  intro e
  exact H.out hz (by rw [eq_neg_of_add_eq_zero_right e,norm_neg,hx])

theorem Regular.nz (J : Regular j) (hy : ‖y‖ = 1) : y+j ≠ 0 := by
  intro e
  exact J.2 (by rw [eq_neg_of_add_eq_zero_right e,norm_neg,hy])

theorem aligned_iff (hx : x+1+z ≠ 0) (hy : y+j ≠ 0) :
    code (x+1+z) = code (y+j) ↔ Aligned j x z (conj y) := by
  rw [code,code,div_eq_div_iff (by simpa only [map_ne_zero] using hx) (by simpa only [map_ne_zero] using hy),
    map_add,map_ratCast,map_add,map_add,map_one,mul_comm (y+_)]
  simp only [Aligned,starRingEnd_self_apply]

theorem join (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hz : ∃ m : ℕ, 0 < m ∧ z^m = 1)
    (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1) :
    ∃ h : ℕ, 0 < h ∧ x^h = 1 ∧ z^h = 1 ∧ y^h = 1 := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨k,hk,hz⟩ := hz
  obtain ⟨n,hn,hy⟩ := hy
  exact ⟨m*k*n,by positivity,by rw [pow_mul,pow_mul,hx,one_pow,one_pow],
    by rw [pow_mul,pow_mul',hz,one_pow,one_pow],by rw [pow_mul',hy,one_pow]⟩

theorem High.cut (H : High z l) (J : Regular j)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hz : ∃ m : ℕ, 0 < m ∧ z^m = 1)
    (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (he : code (x+1+z) = code (y+j)) : x = 1 ∨ x = z ∨ conj y = y := by
  obtain ⟨m,hm,hx,hz,hy⟩ := join hx hz hy
  have hn := H.nonzero (pow_unit hm hz) (pow_unit hm hx)
  by_contra! h
  exact H.separated hm J.1 J.2 hx hz (conjugate hy) h.1 h.2.1
    (by rw [starRingEnd_self_apply];exact h.2.2) hn
    ((aligned_iff hn (J.nz (pow_unit hm hy))).mp he)


theorem rational_inject {r : ℚ} (H : High z l) (R : Regular r) (J : Regular j)
    (hz : ∃ m : ℕ, 0 < m ∧ z^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (he : code (z+r) = code (y+j)) :
    (j = r ∧ y = z) ∨ (j = -r ∧ y = -z) := by
  have hv : fan (-(r:ℂ)) z = fan (-(j:ℂ)) y := by
    rw [fan,fan,sub_neg_eq_add,sub_neg_eq_add];exact he
  have h₀ := H.ne (show 0 < 6 by decide) (by decide)
  have hi : ∀ t : ℂ, (∃ m : ℕ, 0 < m ∧ t^m = 1) →
      fan (-(r:ℂ)) z = fan (-(r:ℂ)) t → z = t := by
    intro t ht hf
    by_contra h
    apply h₀
    exact (direction_secant_order (dvd_refl 6) (one_pow 6)
      (neg_mem (IntermediateField.algebraMap_mem _ r)) (Regular.real r) R.left R.out hz ht h hf).1
  have ha : (-(r:ℂ))^2 = (-(j:ℂ))^2 := by
    by_contra hd
    have b : Base 6 (-(r:ℂ)) (-(j:ℂ)) := ⟨by decide,by decide,⟨1,one_pow _,
      neg_mem (IntermediateField.algebraMap_mem _ r),
      neg_mem (IntermediateField.algebraMap_mem _ j)⟩,
      Regular.real r,Regular.real j,R.left,J.left,R.out,J.out,hd⟩
    exact h₀ (b.sixth_cut hz hy hv).1
  have hc : j^2 = r^2 := by rw [neg_sq,neg_sq] at ha;exact_mod_cast ha.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with e|e
  · subst j
    exact .inl ⟨rfl,(hi _ hy hv).symm⟩
  subst j
  have he' : z = -y := by
    obtain ⟨m,hm,hy⟩ := hy
    apply hi _ ⟨2*m,by omega,by rw [pow_mul,neg_sq,pow_right_comm,hy,one_pow]⟩
    rw [hv,fan,fan,Rat.cast_neg,neg_neg,show -y- -(r:ℂ) = -(y-r) by ring,code_neg]
  exact .inr ⟨rfl,by rw [he',neg_neg]⟩

theorem half : Regular ((1:ℚ)/2) := Regular.val (by norm_num) (by norm_num)

theorem twice : Regular 2 := Regular.val (by norm_num) (by norm_num)

theorem first_code (z : ℂ) : code (1+1+z) = code (z+((2:ℚ):ℂ)) := by
  congr 1
  push_cast
  ring

theorem last_code (z : ℂ) : code (z+1+z) = code (z+↑((1:ℚ)/2)) := by
  have he : z+1+z = 2*(z+↑((1:ℚ)/2)) := by push_cast;ring
  rw [he,code,code,map_mul,map_ofNat,mul_div_mul_left _ _ two_ne_zero]

end Radius

end Directions
