/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadClass

/-!
# Interpolation on the dyadic panels
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {a d r s t w x y z u b c : ℂ} {k : ℕ} {F : Form}

theorem Quad.interpolate (h : Quad x y z u b c) (hx : 1≠x) (hy : 1≠y) (hxy : x≠y)
    (hu : 1≠u) (hb : 1≠b) (hub : u≠b) :
    ∃ G : Form, G.Proper ∧ G.Holds 1 1 ∧ G.Holds x u ∧ G.Holds y b ∧ G.Holds z c := by
  let A := (1-x)*(1-b)
  let B := (1-u)*(1-y)
  have hn : A≠0 := mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hb)
  have hm : B≠0 := mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hy)
  refine ⟨⟨A-B,B*x-A*y,A*u-B*b,B*x*b-A*y*u⟩,?_,?_,?_,?_,?_⟩
  · simp only [Form.Proper]
    rw [←sub_ne_zero]
    rw [show (A-B)*(B*x*b-A*y*u)-(B*x-A*y)*(A*u-B*b)=A*B*(x-y)*(b-u) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn hm) (sub_ne_zero.mpr hxy)) (sub_ne_zero.mpr hub.symm)
  · simp only [Form.Holds,A,B];ring
  · simp only [Form.Holds];ring
  · simp only [Form.Holds];ring
  simp only [Form.Holds,A,B]
  unfold Quad at h
  linear_combination h

theorem mixed_of_fixed (hf : F.Proper) (h₀ : F.Holds 1 1) (h₁ : F.Holds x u)
    (hx : x^(2*2^k)=1) (hu : u^(2*2^k)= -1) : F.Mixed := by
  unfold Form.Holds at h₀ h₁
  unfold Form.Proper at hf
  constructor
  · by_contra! hn
    rw [hn.1,hn.2,zero_mul] at hf
    rw [hn.1,hn.2,zero_mul,zero_add,add_zero,mul_one,mul_one] at h₀
    have hb : F.b≠0 := fun he => hf (by rw [he,zero_mul])
    rw [hn.1,hn.2,zero_mul,zero_add,add_zero,←h₀] at h₁
    have := mul_left_cancel₀ hb h₁
    rw [this,hx] at hu
    norm_num at hu
  by_contra! hn
  rw [hn.1,hn.2,zero_mul] at hf
  rw [hn.1,hn.2,add_zero,zero_mul,zero_add,mul_one,mul_one] at h₀
  have ha : F.a≠0 := fun he => hf (by rw [he,zero_mul])
  rw [hn.1,hn.2,add_zero,zero_mul,zero_add,←h₀,mul_assoc] at h₁
  have he := mul_left_cancel₀ ha (h₁.trans (mul_one _).symm)
  have hh := congrArg (· ^ (2*2^k)) he
  rw [mul_pow,hx,hu,one_pow] at hh;norm_num at hh

theorem cubic_not_sign (hw : IsPrimitiveRoot w 3) (k : ℕ) : w^(2*2^k)≠1 ∧ w^(2*2^k)≠ -1 := by
  have hn : ¬3∣2^(k+2) := (Nat.prime_three.coprime_iff_not_dvd).mp
    ((show Nat.Coprime 3 2 by decide).pow_right _)
  constructor <;> intro e <;> apply hn <;> apply hw.dvd_of_pow_eq_one <;>
    rw [pow_succ,pow_succ',pow_mul,e] <;> norm_num

namespace Angles
variable (h : Angles k a d r s t)
include h

theorem size : (panel a d r s t w).card=4 := by
  have h₀ : 1≠d*r := by
    intro he
    have hn : (d*r)^(2^k)= -1 := by
      rw [mul_pow,h.split,neg_mul,←sq,←pow_mul,mul_comm (2^k),h.high]
    rw [←he,one_pow] at hn;norm_num at hn
  have h₁ : 1≠a*r := by
    intro he
    have hf := congrArg (· ^ (2*2^k)) he
    rw [one_pow,mul_pow,h.input,h.high] at hf;norm_num at hf
  have h₂ : 1≠a*d := by
    intro he
    have hf := congrArg (· ^ (2*2^k)) he
    rw [one_pow,mul_pow,h.input,h.middle] at hf;norm_num at hf
  have h₃ : d*r≠a*r := by
    intro he
    have hf := congrArg (· ^ (2*2^k)) (mul_right_cancel₀ h.rx he)
    rw [h.middle,h.input] at hf;norm_num at hf
  have h₄ : d*r≠a*d := by
    intro he
    have hf := congrArg (· ^ (2*2^k)) he
    rw [mul_pow,mul_pow,h.middle,h.high,h.input] at hf;norm_num at hf
  have h₅ : a*r≠a*d := by
    intro he
    have hf := congrArg (· ^ (2^k)) (mul_left_cancel₀ h.ax he)
    rw [h.split] at hf
    exact pow_ne_zero _ h.rx (neg_eq_self.mp hf.symm)
  simp [panel,h₀,h₁,h₂,h₃,h₄,h₅]

theorem interpolate (hw : IsPrimitiveRoot w 3) (hp : Mark a d r s t) :
    ∃ F : Form,F.Proper ∧ F.Mixed ∧ ∀ e∈panel a d r s t w,F.Holds e.1 e.2 := by
  have hc := (h.mark_iff hw).mpr hp
  have hn : (d*r)^(2^k)= -1 := by
    rw [mul_pow,h.split,neg_mul,←sq,←pow_mul,mul_comm (2^k),h.high]
  have hd : (d*r)^(2*2^k)=1 := by rw [mul_pow,h.middle,h.high,mul_one]
  have ht : (s*t)^(2*2^k)= -1 := by rw [mul_pow,h.slope,h.low,mul_one]
  have hy : (a*r)^(2*2^k)= -1 := by rw [mul_pow,h.input,h.high,mul_one]
  have hu : (w*t)^(2*2^k)=w^(2*2^k) := by rw [mul_pow,h.low,mul_one]
  obtain ⟨F,hf,h₀,h₁,h₂,h₃⟩ := hc.interpolate
    (by intro e;rw [←e,one_pow] at hn;norm_num at hn)
    (by intro e;rw [←e,one_pow] at hy;norm_num at hy)
    (by intro e;rw [e,hy] at hd;norm_num at hd)
    (by intro e;rw [←e,one_pow] at ht;norm_num at ht)
    (by intro e;rw [←e,one_pow] at hu;exact (cubic_not_sign hw k).1 hu.symm)
    (by intro e;rw [←e,ht] at hu;exact (cubic_not_sign hw k).2 hu.symm)
  refine ⟨F,hf,mixed_of_fixed hf h₀ h₁ hd ht,?_⟩
  intro e he
  simp only [panel,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  exact h₃

end Angles


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
