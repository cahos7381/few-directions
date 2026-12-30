/-
Few Directions Project. Apache-2.0.
Adapted from the project's work on chords and valuations.
-/
module

public import Fourteen.Base
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Elementary valuation estimates for roots of unity
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Fourteen.Residue

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {h m d : ℕ} {x u z : ℂ}

theorem valroot (v : Valuation ℂ Γ) (hh : 0<h) (hx : x∈roots h) : v x=1 := by
  have h := congrArg v ((mem_roots hh).mp hx)
  rw [map_pow,map_one] at h
  rcases lt_trichotomy (v x) 1 with hl|hl|hl
  · exact ((pow_lt_one₀ zero_le hl hh.ne').ne h).elim
  · exact hl
  exact ((one_lt_pow₀ hl hh.ne').ne h.symm).elim

theorem vpower (hx : v x=1) (h : v (x-1)<1) (n : ℕ) : v (x^n-1)<1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show x^n*x-1=(x^n-1)*x+(x-1) by ring]
    exact v.map_add_lt (by rwa [map_mul,hx,mul_one]) h

theorem kernel_order (hd : 0<d) (hu : u∈roots d) (hn : u≠1) (hv : v (u-1)<1) :
    v (d:ℂ)<1 := by
  have hs : (∑ i∈range d,u^i)=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,(mem_roots hd).mp hu,sub_self,zero_mul]
  have ht := v.map_sum_lt (s:=range d) (f:=fun i => u^i-1) one_ne_zero
    (fun i _ => vpower (valroot v hd hu) hv i)
  simpa only [sum_sub_distrib,hs,sum_const,card_range,nsmul_eq_mul,mul_one,zero_sub,v.map_neg] using ht

theorem coprime_unit (hm : m.Coprime d) (hv : v (d:ℂ)<1) : v (m:ℂ)=1 := by
  have hl : v (m:ℂ)≤1 := natCast_mem v.valuationSubring _
  apply hl.eq_or_lt.resolve_right
  intro hn
  obtain ⟨a,b,he⟩ := hm.isCoprime
  have ha : v (a:ℂ)≤1 := intCast_mem v.valuationSubring _
  have hb : v (b:ℂ)≤1 := intCast_mem v.valuationSubring _
  have h : (a:ℂ)*m+(b:ℂ)*d=1 := by exact_mod_cast he
  have hh : v ((a:ℂ)*m+(b:ℂ)*d)<1 := by
    apply v.map_add_lt
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt (by rwa [one_mul])
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hb zero_le).trans_lt (by rwa [one_mul])
  rw [h,map_one] at hh
  exact lt_irrefl _ hh

theorem finite_place (h : ¬IsIntegral ℤ z) :
    ∃ V : ValuationSubring ℂ, 1<V.valuation z := by
  let R := (integralClosure ℤ ℂ).toSubring
  have hz : z∉R := h
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hz
  exact ⟨V,lt_of_not_ge (fun h => hv ((V.valuation_le_one_iff _).mp h))⟩

theorem primitive_cube {w : ℂ} (h : IsPrimitiveRoot w 3) : w^2+w+1=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (h.ne_one (by decide)))
  linear_combination h.pow_eq_one

end Fourteen.Residue
