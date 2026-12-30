/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadSolve

/-!
# A dyadic trace leaves at most a cubic residual factor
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

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {z w : ℂ} {k h : ℕ}

theorem dyadic_close (hv : v 2<1) (hz : z^(2^k)=1) : v (z-1)<1 := by
  induction k generalizing z with
  | zero =>
    have hx : z=1 := by simpa using hz
    simp [hx]
  | succ k ih =>
    have h₁ := ih (z:=z^2) (by rwa [←pow_mul,←pow_succ'])
    have hu : v z=1 := valroot v (by positivity) ((mem_roots (by positivity)).mpr hz)
    have hl : v (2*(z-1))<1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (v.map_sub_le hu.le (map_one v).le) zero_le) (by rwa [mul_one])
    have hh := v.map_sub_lt h₁ hl
    rw [show z^2-1-2*(z-1)=(z-1)^2 by ring,map_pow] at hh
    exact lt_of_not_ge fun e => hh.not_ge (one_le_pow₀ e)

theorem trace_six (hv : v 2<1) (hh : 0<h) (hw : w^h=1) (he : v (w-1)=1)
    (hg : ∀ σ : ℂ ≃+* ℂ, (∀ x : ℂ, x^(2^k)=1 → σ x=x) → σ (tr w)=tr w) :
    w^6=1 := by
  obtain ⟨i,j,hj,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hh.ne'
  let m := 2^(i+k)
  have hm : 0<m := by unfold m; positivity
  have hc : Nat.Coprime 2 j := Nat.coprime_two_left.mpr hj
  obtain ⟨n,h₁,h₂⟩ := Nat.chineseRemainder (hc.pow_left (i+k)) 1 2
  have hn : n.Coprime (m*j) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,h₁.gcd_eq,Nat.gcd_one_left]
    rw [Nat.coprime_iff_gcd_eq_one,h₂.gcd_eq]
    exact hc
  have hj' := hj.pos
  obtain ⟨σ,hσ⟩ := power_galois (by positivity) hn
  have hu (x : ℂ) (hx : x^m=1) : σ x=x := by
    have h₃ : x^(m*j)=1 := by rw [pow_mul,hx,one_pow]
    rw [hσ x ((mem_roots (by positivity)).mpr h₃),pow_eq_pow_of_modEq h₁ hx,pow_one]
  have ht (x : ℂ) (hx : x^j=1) : σ x=x^2 := by
    have h₃ : x^(m*j)=1 := by rw [mul_comm,pow_mul,hx,one_pow]
    rw [hσ x ((mem_roots (by positivity)).mpr h₃),pow_eq_pow_of_modEq h₂ hx]
  have hs := hg σ (fun x hx => hu x (by unfold m;rw [add_comm,pow_add,pow_mul,hx,one_pow]))
  have hp : w≠0 := by
    intro e;rw [e,zero_pow hh.ne'] at hw;exact zero_ne_one hw
  have hq := ht (w^(2^i)) (by rwa [←pow_mul])
  have hr := hu (w^j) (by unfold m;rw [pow_add,pow_mul,←pow_mul w j,mul_comm j,hw,one_pow])
  rw [map_pow] at hq hr
  rw [tr_map,tr_eq ((map_ne_zero_iff σ σ.injective).mpr hp) hp] at hs
  rcases hs with hs|hs
  · have he' : w^(2^i)=1 := by
      apply mul_left_cancel₀ (pow_ne_zero (2^i) hp)
      rw [mul_one,←sq,←hq,hs]
    exact ((dyadic_close hv he').ne he).elim
  rw [hs,inv_pow] at hq hr
  have h₃ : (w^(2^i))^3=1 := by rw [pow_succ,←hq,inv_mul_cancel₀ (pow_ne_zero _ hp)]
  have h₄ : (w^j)^2=1 := by
    rw [sq];exact (congrArg (· * w^j) hr.symm).trans (inv_mul_cancel₀ (pow_ne_zero _ hp))
  apply Polar.injective_power hj' (hc.pow_left i) _ (one_mem_roots hj')
  · rw [←pow_mul,mul_comm,pow_mul,show (6:ℕ)=3*2 by decide,pow_mul,h₃,one_pow,one_pow]
  rw [mem_roots hj',←pow_mul,mul_comm,pow_mul,show (6:ℕ)=2*3 by decide,pow_mul,h₄,one_pow]

theorem primitive_three (hw : w^3=1) (he : w≠1) : IsPrimitiveRoot w 3 := by
  apply IsPrimitiveRoot.mk_of_lt w (by decide) hw
  intro i hi hj
  rcases (show i=1 ∨ i=2 by omega) with h|h
  · rwa [h,pow_one]
  intro hx
  rw [h] at hx
  exact he (by rw [show (3:ℕ)=2+1 by decide,pow_succ,hx,one_mul] at hw;exact hw)

theorem trace_cube (hv : v 2<1) (hh : 0<h) (hw : w^h=1) (he : v (w-1)=1)
    (hg : ∀ σ : ℂ ≃+* ℂ, (∀ x : ℂ, x^(2^k)=1 → σ x=x) → σ (tr w)=tr w) :
    IsPrimitiveRoot w 3 ∨ IsPrimitiveRoot (-w) 3 := by
  have hs := trace_six hv hh hw he hg
  rw [show (6:ℕ)=3*2 by decide,pow_mul,sq_eq_one_iff] at hs
  rcases hs with hs|hs
  · exact Or.inl (primitive_three hs (by intro h;rw [h,sub_self,map_zero] at he;exact zero_ne_one he))
  right
  apply primitive_three (by rw [show (-w)^3= -(w^3) by ring,hs,neg_neg])
  intro h
  rw [show w= -1 by linear_combination -h,show (-1:ℂ)-1= -2 by ring,v.map_neg] at he
  exact hv.ne he


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
