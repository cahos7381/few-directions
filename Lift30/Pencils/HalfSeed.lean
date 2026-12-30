/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfPrimes

/-!
# The fractional linear map for both pentagon orientations
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {d : ℕ} {w u b : ℂ} {t : ℂ × ℂ}

structure Seed (v : Valuation ℂ Γ) (w u b : ℂ) (d : ℕ) : Prop where
  primitive : IsPrimitiveRoot w 3
  pos : 0<d
  coprime : Nat.Coprime 6 d
  root : u∈roots d
  not_one : u≠1
  close : v (u-1)<1
  orientation : b=u ∨ b=u⁻¹

def rotor (w u b : ℂ) : Form := ⟨-(w+b*u),w*u+b,w*u+b,-(w+b*u)⟩

private theorem reciprocal {a b x y : ℂ} (hx : x≠0) (hy : y≠0)
    (h : (Form.mk a b b a).Holds x y) : (Form.mk a b b a).Holds x⁻¹ y⁻¹ := by
  simp only [Form.Holds] at h ⊢
  field_simp
  linear_combination -h

namespace Seed
variable (s : Seed v w u b d)
include s

theorem small_char : v 2=1 ∧ v 3=1 := by
  have h := kernel_order s.pos s.root s.not_one s.close
  exact ⟨by simpa using coprime_unit (Nat.Coprime.of_dvd_left (by decide : 2∣6) s.coprime) h,
    by simpa using coprime_unit (Nat.Coprime.of_dvd_left (by decide : 3∣6) s.coprime) h⟩

theorem other : b∈roots d := by
  rcases s.orientation with rfl|rfl
  · exact s.root
  rw [mem_roots s.pos,inv_pow,(mem_roots s.pos).mp s.root,inv_one]

theorem pos6 : 0<6*d := by have := s.pos;omega

theorem nw : w≠0 := s.primitive.ne_zero (by decide)
theorem nu : u≠0 := unit_ne (roots_unit s.pos s.root)
theorem nb : b≠0 := unit_ne (roots_unit s.pos s.other)

theorem rooted (ht : t∈pentagon w u b) : t.1∈roots (6*d) ∧ t.2∈roots (6*d) := by
  have hw : w^(6*d)=1 := by
    rw [show (6:ℕ)=3*2 by decide,pow_mul,pow_mul,s.primitive.pow_eq_one,one_pow,one_pow]
  have hu : u^(6*d)=1 := by rw [mul_comm,pow_mul,(mem_roots s.pos).mp s.root,one_pow]
  have hb : b^(6*d)=1 := by rw [mul_comm,pow_mul,(mem_roots s.pos).mp s.other,one_pow]
  have hp {z : ℂ} : (z^3)^(6*d)=(z^(6*d))^3 := by rw [←pow_mul,←pow_mul,mul_comm]
  have hq : (w^2)^(6*d)=1 := by rw [←pow_mul,mul_comm,pow_mul,hw,one_pow]
  have hn {z : ℂ} : (-z)^(6*d)=z^(6*d) := by
    rw [pow_mul,pow_mul,show (-z)^6=z^6 by ring]
  simp only [pentagon,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;>
    simp only [mem_roots s.pos6,hn,hp,mul_pow,inv_pow,div_pow,hq,hu,hb,hw,one_pow,inv_one,
      mul_one,div_one,and_self]

theorem holds (ht : t∈pentagon w u b) : (rotor w u b).Holds t.1 t.2 := by
  have hw := s.nw
  have hu := s.nu
  have hb := s.nb
  have hc := s.primitive.pow_eq_one
  have h₁ : (rotor w u b).Holds u (-(w/b)) := by
    simp only [rotor,Form.Holds]
    field_simp
    ring
  have h₂ : (rotor w u b).Holds (u^3)⁻¹ (w*b) := by
    have he : (b-u)*(b*u-1)=0 := by
      rcases s.orientation with h|h
      · rw [h,sub_self,zero_mul]
      rw [h,inv_mul_cancel₀ hu,sub_self,mul_zero]
    simp only [rotor,Form.Holds]
    field_simp
    linear_combination b*(u^4-1)*(primitive_cube s.primitive) + w*(u^2-1)*he
  simp only [pentagon,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · simp only [rotor,Form.Holds];ring
  · exact h₂
  · have he := reciprocal (inv_ne_zero (pow_ne_zero 3 hu)) (mul_ne_zero hw hb) h₂
    have hg : (w*b)⁻¹=w^2/b := by field_simp;linear_combination -hc
    rw [inv_inv,hg] at he;exact he
  · exact h₁
  have he := reciprocal hu (neg_ne_zero.mpr (div_ne_zero hw hb)) h₁
  have hg : (-(w/b))⁻¹= -(w^2*b) := by field_simp;linear_combination hc
  rw [hg] at he;exact he

end Seed
end Residue
end HalfFan

end Directions.BandGap.Lift

