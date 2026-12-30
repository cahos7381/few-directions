/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfStrict
public import Lift30.Pencils.HalfField

/-!
# The residue characteristic and existence of the fifth-root example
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
  {m d : ℕ} {u w : ℂ}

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

theorem cube_separated (hv : v 3=1) (hw : IsPrimitiveRoot w 3) : v (w-1)=1 := by
  have hu := valroot v (by decide : 0<3) ((mem_roots (by decide)).mpr hw.pow_eq_one)
  have he : (w-1)*(w^2-1)=3 := by
    linear_combination hw.pow_eq_one - (primitive_cube hw)
  have ht := v.map_sub_le (show v (w^2)≤1 by rw [map_pow,hu,one_pow]) (map_one v).le
  refine (v.map_sub_le hu.le (map_one v).le).antisymm ?_
  rw [←hv,←he,map_mul]
  exact (mul_le_mul_of_nonneg_left ht zero_le).trans_eq (mul_one _)

theorem fifth_place : ∃ V : ValuationSubring ℂ,V.valuation 5<1 := by
  have h : ¬IsIntegral ℤ ((5:ℂ)⁻¹) := by
    intro hi
    have hh : IsIntegral ℤ ((1:ℚ)/5) := by
      rw [←isIntegral_ratCast_iff (K:=ℂ)]
      simpa using hi
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
    change (z:ℚ)=1/5 at hz
    have he : z*5=1 := by exact_mod_cast (eq_div_iff (by norm_num : (5:ℚ)≠0)).mp hz
    omega
  obtain ⟨V,hv⟩ := finite_place h
  rw [map_inv₀,one_lt_inv₀ (show 0<V.valuation 5 from pos_iff_ne_zero.mpr (by simp))] at hv
  exact ⟨V,hv⟩

theorem fifth_close (hv : v 5<1) (hu : IsPrimitiveRoot u 5) : v (u-1)<1 := by
  have hp : (u-1)^5=5*(2*u^3+u-2*u^2-u^4) := by linear_combination hu.pow_eq_one
  have hx := valroot v (by decide : 0<5) ((mem_roots (by decide)).mpr hu.pow_eq_one)
  have ha (i : ℕ) : v (u^i)≤1 := by rw [map_pow,hx,one_pow]
  have hb (i : ℕ) : v (2*u^i)≤1 := by
    rw [two_mul]
    exact v.map_add_le (ha i) (ha i)
  have ht := v.map_sub_le (v.map_sub_le (v.map_add_le (hb 3) hx.le) (hb 2)) (ha 4)
  have hs : v (u-1)^5<1 := by
    rw [←map_pow,hp,map_mul]
    exact (mul_le_mul_of_nonneg_left ht zero_le).trans_lt (by rwa [mul_one])
  exact lt_of_not_ge fun h => hs.not_ge (one_le_pow₀ h)

end Residue
end HalfFan

end Directions.BandGap.Lift

