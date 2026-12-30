/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuResultant

/-!
# The quartic forced by the second sector pattern
-/

@[expose] public section
noncomputable section
namespace Directions.BandGap.Lift.Fu
open Doubling

theorem eliminate (x a b c : ℂ) (σ : ℂ ≃+* ℂ)
    (hx : x ≠ 0) (_h1 : x ≠ 1) (hd : x^2+σ x ≠ 0)
    (ha : σ a = 2*a^2-1) (hb : σ b = 2*b^2-1) (hc : σ c = 2*c^2-1)
    (hs : (a+b)*(x^2+σ x) = 2*x*(x-1)) (ht : (1-a)*(1-b)*(x^2+σ x) = 1)
    (hq : (x^2+σ x)*(c^2+(a+b)*c)+x*(x-2) = 0) :
    ∃ A, (A=a ∨ A=b) ∧ 2*x*(1-A)=1 ∧ 16*A^4-8*A^3-16*A^2+8*A+1=0 := by
  let A := 1-(2*x)⁻¹
  have hA : 2*x*(1-A)=1 := by
    unfold A
    rw [sub_sub_cancel,mul_inv_cancel₀ (mul_ne_zero (by norm_num) hx)]
  have hy : σ x ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hx
  have he := positive x a b σ hd ha hb hs ht
  obtain ⟨hY,hB,hC⟩ := identify _ _ _ _ _ _ hx hy hA he hs ht hq
  have hD : σ A = twice A := by
    have hE := congrArg σ hA
    simp only [map_ofNat,map_one,map_mul,map_sub] at hE
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hy)
    unfold twice
    linear_combination hY-hE
  exact ⟨A,hB,hA,force_target _ _ σ hD hc hC⟩

end Directions.BandGap.Lift.Fu
