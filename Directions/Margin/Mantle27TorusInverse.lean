module

public import Directions.Margin.Mantle27TorusLargeSide

/-!
# Reciprocal values at two distinct noninverse points remain separated
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {m : ℕ} {s x y : ℂ}

theorem inv_diff (hm : Odd m) (hs : Sign s)
    (hx : x^m = s) (hy : y^m = s) (hne : x ≠ y) (hinv : x ≠ y⁻¹) :
    (P x-P y)⁻¹ ∈ O := by
  obtain ⟨hx',_,hnx⟩ := signed_mem hm.pos hx hs
  obtain ⟨hy',_,hny⟩ := signed_mem hm.pos hy hs
  have hd := separated hm hs hx hy hne
  have he : (x*y)^m=1 := by rw [mul_pow,hx,hy,← sq,Frame.sq_sign hs]
  have hu := root_minus_inv hm he (fun h => hinv (eq_inv_of_mul_eq_one_left h))
  rw [show P x-P y = (x-y)*(x*y-1)*(x*y)⁻¹ by unfold P;field_simp;ring,
    mul_inv,inv_inv,mul_inv]
  exact O.mul_mem (O.mul_mem hd hu) (O.mul_mem hx' hy')

theorem no_half_diff {u v : ℂ}
    (hx : x*u = 1) (hy : y*v = 1)
    (hx' : x ∈ O) (hy' : y ∈ O) (hu : u ∈ O) (hv : v ∈ O)
    (hd : (x-y)⁻¹ ∈ O) (hne : x ≠ y) :
    (u^2-v^2)/2 ∉ O := by
  intro he
  have hw : (u-v)^2/2 ∈ O := by
    convert O.sub_mem he (O.mul_mem hv (O.sub_mem hu hv)) using 1
    ring
  have hi : (u-v)*(-(x*y)*(x-y)⁻¹)=1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_assoc,mul_assoc _ (x-y)⁻¹,inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
    linear_combination x*hy-y*hx
  apply half_not_mem
  convert O.mul_mem hw (O.pow_mem (O.mul_mem (O.neg_mem (O.mul_mem hx' hy')) hd) 2) using 1
  have ht := congrArg (fun z : ℂ => z^2) hi
  change ((u-v)*(-(x*y)*(x-y)⁻¹))^2 = 1^2 at ht
  linear_combination -ht/2

end Dyadic

end Directions.Biquad
