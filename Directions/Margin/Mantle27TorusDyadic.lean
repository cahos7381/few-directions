module

public import Directions.Margin.Mantle27TorusRim
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation at odd-spaced roots after inverting odd denominators
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

/-- Algebraic integers with an odd rational denominator. -/
def O : Subring ℂ where
  carrier := {x | ∃ n : ℕ, Odd n ∧ IsIntegral ℤ (n*x)}
  zero_mem' := ⟨1,odd_one,by simpa using (isIntegral_zero (R:=ℤ) (B:=ℂ))⟩
  one_mem' := ⟨1,odd_one,by simpa using (isIntegral_one (R:=ℤ) (B:=ℂ))⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    refine ⟨n*m,hn.mul hm,?_⟩
    rw [Nat.cast_mul,show (n:ℂ)*m*(x+y) = m*(n*x)+n*(m*y) by ring]
    exact ((isIntegral_natCast m).mul hx).add ((isIntegral_natCast n).mul hy)
  mul_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    refine ⟨n*m,hn.mul hm,?_⟩
    rw [Nat.cast_mul,mul_mul_mul_comm]
    exact hx.mul hy
  neg_mem' := by
    rintro x ⟨n,hn,hx⟩
    exact ⟨n,hn,by rw [mul_neg]; exact hx.neg⟩

theorem int_mem {z : ℂ} (hz : IsIntegral ℤ z) : z ∈ O :=
  ⟨1,odd_one,by simpa using hz⟩

theorem half_not_mem : (2:ℂ)⁻¹ ∉ O := by
  rintro ⟨m,hm,h⟩
  have hh : IsIntegral ℤ ((m:ℚ)/2) := by
    rw [← isIntegral_ratCast_iff (K:=ℂ)]
    push_cast
    rwa [div_eq_mul_inv]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  change (z:ℚ) = m/2 at hz
  have he : z*2 = (m:ℤ) := by exact_mod_cast (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp hz
  rw [Nat.odd_iff] at hm
  omega

theorem odd_inv_mem {m : ℕ} (hm : Odd m) : (m:ℂ)⁻¹ ∈ O := by
  refine ⟨m,hm,?_⟩
  rw [mul_inv_cancel₀ (by exact_mod_cast hm.pos.ne')]
  exact isIntegral_one

theorem root_mem {x : ℂ} {n : ℕ} (hn : 0 < n) (hx : x^n = 1) : x ∈ O := by
  apply int_mem
  apply IsIntegral.of_pow hn
  rw [hx]
  exact isIntegral_one

theorem signed_mem {x s : ℂ} {m : ℕ} (hm : 0 < m) (hx : x^m = s) (hs : Sign s) :
    x ∈ O ∧ x⁻¹ ∈ O ∧ x ≠ 0 := by
  have h : x^(m*2) = 1 := by rw [pow_mul,hx,Frame.sq_sign hs]
  have hn : 0 < m*2 := by omega
  refine ⟨root_mem hn h,root_mem hn (by rw [inv_pow,h,inv_one]),?_⟩
  intro hz
  rw [hz,zero_pow hn.ne'] at h
  exact zero_ne_one h

theorem root_minus_inv {x : ℂ} {m : ℕ} (hm : Odd m)
    (hx : x^m = 1) (h : x ≠ 1) : (x-1)⁻¹ ∈ O := by
  have ht := root_mem hm.pos hx
  have hg : ∑ i ∈ range m, x^i = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [mul_geom_sum,hx,sub_self,mul_zero]
  let S := ∑ i ∈ range m, ∑ j ∈ range i, x^j
  have hs : S ∈ O := O.sum_mem (fun _ _ => O.sum_mem (fun j _ => O.pow_mem ht j))
  have he : (x-1)*S = -(m:ℂ) := by
    unfold S
    rw [mul_sum]
    simp only [mul_geom_sum,sum_sub_distrib,hg,sum_const,card_range,nsmul_eq_mul,
      mul_one,zero_sub]
  have hi : (x-1)⁻¹ = -S*(m:ℂ)⁻¹ := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr h),← mul_assoc,mul_neg,he,neg_neg,
      mul_inv_cancel₀ (by exact_mod_cast hm.pos.ne')]
  rw [hi]
  exact O.mul_mem (O.neg_mem hs) (odd_inv_mem hm)

theorem separated {x y t : ℂ} {m : ℕ} (hm : Odd m) (ht : Sign t)
    (hx : x^m = t) (hy : y^m = t) (hne : x ≠ y) : (x-y)⁻¹ ∈ O := by
  obtain ⟨_,hv,hn⟩ := signed_mem hm.pos hy ht
  have hr : (x/y)^m = 1 := by rw [div_pow,hx,hy,div_self ht.ne]
  have hc := root_minus_inv hm hr (mt (div_eq_one_iff_eq hn).mp hne)
  rw [show x-y = (x/y-1)*y by field_simp,mul_inv]
  exact O.mul_mem hc hv

theorem interpolation {R : Subring ℂ} {P : ℂ[X]} {S : Finset ℂ}
    (hm : ∀ z ∈ S, z ∈ R) (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x-y)⁻¹ ∈ R)
    (he : ∀ z ∈ S, P.eval z ∈ R) (hc : P.natDegree < S.card)
    {z : ℂ} (hz : z ∈ R) : P.eval z ∈ R := by
  have hl : P.degree < S.card := degree_le_natDegree.trans_lt (by exact_mod_cast hc)
  rw [Lagrange.eq_interpolate (v:=id) Function.injective_id.injOn hl,
    Lagrange.interpolate_apply,eval_finsetSum]
  apply R.sum_mem
  intro i hi
  rw [eval_mul,eval_C,Lagrange.basis,eval_prod]
  apply R.mul_mem (he i hi)
  apply R.prod_mem
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  simp only [Lagrange.basisDivisor,id_eq,eval_mul,eval_C,eval_sub,eval_X]
  exact R.mul_mem (hd i hi j hj' hne.symm) (R.sub_mem hz (hm j hj'))

end Dyadic

end Directions.Biquad
