/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenOpposite

/-!
# Excluding all simultaneous antipodes for the generic six-point family
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six
namespace Ten

variable {m h : ℕ} {ω z p q u : ℂ} {σ : ℂ ≃+* ℂ}

/-- No pair and its simultaneous antipode at any order. -/
def AxisFree (F : Form) : Prop := ∀ h : ℕ, 0<h → Alone h F

theorem coeff_pos (hw : IsPrimitiveRoot ω 3) :
    poleNum (ω^2) (z^2)*(poleDen ω z)^2-poleDen (ω^2) (z^2)*(poleNum ω z)^2 =
    -2*ω*(z-ω)^2*(z-ω^2)^2*(z+ω^2)*(z^3-ω^2) := by
  unfold poleNum poleDen
  linear_combination (-2*ω^9+4*ω^8*z+2*ω^8+2*ω^7*z^3-2*ω^7*z^2-2*ω^7*z-4*ω^6*z^4-2*ω^6*z^3-2*ω^6*z^2-2*ω^6*z-2*ω^6+2*ω^5*z^5+2*ω^5*z^4+2*ω^5*z^3+6*ω^5*z^2+4*ω^5*z+2*ω^5+2*ω^4*z^5+2*ω^4*z^4-4*ω^4*z^3-4*ω^4*z^2-2*ω^4*z+2*ω^3*z^7-4*ω^3*z^5-2*ω^3*z^2-2*ω^3*z-2*ω^3-2*ω^2*z^8-4*ω^2*z^7+2*ω^2*z^6+2*ω^2*z^5+2*ω^2*z^3+4*ω^2*z^2+2*ω^2*z+2*ω^2+2*ω*z^8-2*ω*z^3-2*ω*z^2)*cube_sum hw

theorem coeff_neg (hw : IsPrimitiveRoot ω 3) :
    poleNum (ω^2) (z^2)*(poleDen ω z)^2+poleDen (ω^2) (z^2)*(poleNum ω z)^2 =
    2*z*(z^2+1)*five z := by
  unfold poleNum poleDen five
  linear_combination (2*ω^4*z^6+4*ω^4*z^5+4*ω^4*z^4+4*ω^4*z^3+2*ω^4*z^2-2*ω^3*z^7-4*ω^3*z^6-6*ω^3*z^5-6*ω^3*z^4-4*ω^3*z^3-2*ω^3*z^2+2*ω^2*z^6+2*ω^2*z^5-2*ω^2*z^3-2*ω^2*z^2-2*ω^2*z+2*ω*z^7+2*ω*z^6+4*ω*z^5+6*ω*z^4+6*ω*z^3+4*ω*z^2+2*ω*z-2*z^7-2*z^6-4*z^5-6*z^4-4*z^3-2*z^2-2*z)*cube_sum hw

theorem odd_ratio (hm : Odd m) (hw : IsPrimitiveRoot ω 3) (ho : ω^m=1) (hz : z^m=1)
    (h₉ : z^9≠1) (h₅ : z^5≠1) (h : poleNum ω z=poleDen ω z*u)
    (hu : u^(2*m)=1) : False := by
  obtain ⟨τ,ht⟩ := power_galois (Nat.mul_pos (by decide : 0<2) (positive hm)) (twice_coprime hm)
  have h₂ (v : ℂ) (hv : v^m=1) : τ v=v^2 := by
    rw [ht _ ((mem_roots (Nat.mul_pos (by decide) (positive hm))).mpr (doubled_root hv)),
      pow_add,hv,one_mul]
  have hs : τ u=u^m*u^2 := by
    rw [ht _ ((mem_roots (Nat.mul_pos (by decide) (positive hm))).mpr hu),pow_add]
  have he : poleNum (ω^2) (z^2)=poleDen (ω^2) (z^2)*(u^m*u^2) := by
    simpa only [poleNum,poleDen,map_add,map_mul,map_sub,map_pow,map_one,h₂ _ ho,h₂ _ hz,hs] using
      congrArg τ h
  have h₃ : z^3≠1 := fun ht => h₉ (by rw [show 9=3*3 by decide,pow_mul,ht,one_pow])
  have h₄ : z^3≠ω^2 := by
    intro ht
    apply h₉
    rw [show 9=3*3 by decide,pow_mul,ht,←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  have hw₂ : (ω^2)^m=1 := by rw [←pow_mul,mul_comm,pow_mul,ho,one_pow]
  rw [mul_comm,pow_mul] at hu
  rcases sq_eq_one_iff.mp hu with hpos|hneg
  · have hg := coeff_pos (z:=z) hw
    rw [he,h,hpos] at hg
    have nz : z≠ω := by rintro rfl;exact h₃ hw.pow_eq_one
    have nz' : z≠ω^2 := fun ht => h₃ (by rw [ht,←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])
    have nn : z+ω^2≠0 := fun ht => never_neg hz hw₂ hm (eq_neg_of_add_eq_zero_left ht)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num : (-2:ℂ)≠0) (cube_nonzero hw)) (pow_ne_zero 2 (sub_ne_zero.mpr nz)))
      (pow_ne_zero 2 (sub_ne_zero.mpr nz'))) nn) (sub_ne_zero.mpr h₄)
    linear_combination -hg
  have hg := coeff_neg (z:=z) hw
  rw [he,h,hneg] at hg
  have nn : z^2+1≠0 := by
    intro ht
    exact never_neg (a:=z^2) (by rw [←pow_mul,mul_comm,pow_mul,hz,one_pow]) (one_pow m)
      hm (eq_neg_of_add_eq_zero_left ht)
  have nf : five z≠0 := by
    intro ht
    apply h₅
    unfold five at ht
    linear_combination (z-1)*ht
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ)≠0)
    (unit_ne (root_unit (positive hm) hz))) nn) nf
  linear_combination -hg

end Ten

open Ten
variable {m : ℕ} {ω t z : ℂ}

theorem Shape.axis_free (s : Shape m ω t) (he : t=ω*z) (h₉ : z^9≠1) (h₅ : z^5≠1) :
    AxisFree (pole ω t) := by
  intro h hh x y hx hy ha hb
  rw [pole,ray_iff] at ha hb
  have hz : z^m=1 := by have := s.phase;rw [he,mul_pow,s.power,one_mul] at this;exact this
  have h₁ : tip ω t=conj (tip ω t)*x^2 := by
    linear_combination ((1+conj (tip ω t)*x)*ha+(1-conj (tip ω t)*x)*hb)/2
  apply odd_ratio s.odd s.cube s.power hz h₉ h₅ (u:=x^2)
  · rw [←s.numerator he,←s.denominator he]
    linear_combination z*h₁
  apply torsion_order s.pos _ hh (by rw [←pow_mul,mul_comm,pow_mul,hx,one_pow])
  have hn : conj (tip ω t)≠0 := by simpa using s.nonzero
  rw [show x^2=tip ω t/conj (tip ω t) by rw [eq_div_iff hn,mul_comm];exact h₁.symm]
  have hw := mem_cyc s.pos s.power
  have ht := mem_cyc s.pos s.phase
  rw [s.mirror,tip,dual]
  exact div_mem (sub_mem hw (mul_mem (pow_mem hw 2) (sub_mem ht (inv_mem ht))))
    (add_mem (pow_mem hw 2) (mul_mem hw (sub_mem ht (inv_mem ht))))

end Panel
end Fu

end Directions.BandGap.Lift
