/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfTriple

/-!
# The maximum and admissible orders in residue characteristic three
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
  {h m : ℕ} {x y z w : ℂ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

theorem nine (hv : v 3<1) : Realizes v 9 3 := by
  have hz := Complex.isPrimitiveRoot_exp 9 (by decide)
  generalize Complex.exp _=z at hz
  have hw := hz.pow (by decide) (show (9:ℕ)=3*3 by decide)
  have ha := (mem_roots (by decide : 0<9)).mpr hz.pow_eq_one
  have hu := valroot v (by decide) ha
  have hs := prime_close Nat.prime_three (k:=2) (by simpa using hv) hz.pow_eq_one
  have hp : 0<v (z-1) := pos_iff_ne_zero.mpr (by simpa using sub_ne_zero.mpr (hz.ne_one (by decide)))
  apply powers_triple (by decide) hw ((mem_roots (by decide)).mpr (by
    rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow])) ha
  · have hr := v.map_add_lt (show v ((z-1)^2)<1 by
      rw [map_pow];exact lt_of_le_of_lt (pow_le_of_le_one zero_le hs.le (by decide : (2:ℕ)≠0)) hs)
      (show v (3*z)<1 by rw [map_mul,hu,mul_one];exact hv)
    rw [show z^3-1=(z-1)*((z-1)^2+3*z) by ring,map_mul]
    exact (mul_lt_mul_of_pos_left hr hp).trans_eq (mul_one _)
  have h₂ : v 2=1 := by
    simpa using coprime_unit (show Nat.Coprime 2 3 by decide) (v:=v) (by simpa using hv)
  have hh : v (z+1)=1 := by
    rw [show z+1=2+(z-1) by ring,v.map_add_eq_of_lt_left (hs.trans_eq h₂.symm),h₂]
  rw [show z^2-1=(z-1)*(z+1) by ring,map_mul,hh,mul_one]

theorem ternary_other (hv : v 3<1) (hm : 3<m) (hn : ¬3∣m) : Realizes v (3*m) 3 := by
  have hz := Complex.isPrimitiveRoot_exp m (show m≠0 by omega)
  have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
  generalize Complex.exp _=z at hz
  generalize Complex.exp _=w at hw
  have h₀ : 0<m := by omega
  have hv' : v ((3:ℕ):ℂ)<1 := by simpa
  have hu := coprime_unit (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm hv'
  have hs {x : ℂ} (hx : x^m=1) (he : x≠1) : v (x-1)=1 := by
    have h₁ := (mem_roots h₀).mpr hx
    exact (v.map_sub_le (valroot v h₀ h₁).le (map_one v).le).eq_or_lt.resolve_right
      (fun h => (kernel_order h₀ h₁ he h).ne hu)
  apply powers_triple (v:=v) (by omega) hw (z:=z)
  · rw [mem_roots (by omega),pow_mul,hw.pow_eq_one,one_pow]
  · rw [mem_roots (by omega),mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  · rw [hs hz.pow_eq_one (hz.ne_one (by omega))]
    exact prime_close Nat.prime_three hv' (k:=1) (by rw [pow_one,hw.pow_eq_one])
  rw [hs hz.pow_eq_one (hz.ne_one (by omega))]
  exact hs (by rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow])
    (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega))

theorem cube_size (hx : x^3=y^3) (hy : v y=1) (hn : x≠y) : v (x-y)^2=v 3 := by
  have ny : y≠0 := by intro e;rw [e,map_zero] at hy;exact zero_ne_one hy
  have hu : (x/y)^3=1 := by rw [div_pow,hx,div_self (pow_ne_zero _ ny)]
  have hw := Dyad.primitive_three hu (fun e => hn ((div_eq_one_iff_eq ny).mp e))
  have ht : v (x/y)=1 := valroot v (by decide : 0<3) ((mem_roots (by decide)).mpr hu)
  have hs : (x/y-1)^2= -3*(x/y) := by linear_combination primitive_cube hw
  rw [←Dyad.ratio_level hy,←map_pow,hs,map_mul,v.map_neg,ht,mul_one]

theorem no_six (hv : v 3<1) (a : Sample T X Y 6 F) (e : Expands v T X Y) : T.card≤2 := by
  have h₂ : v 2=1 := by
    simpa using coprime_unit (show Nat.Coprime 2 3 by decide) (v:=v) (by simpa using hv)
  have hl (t : ℂ) : (halfClass T Y 3 t).card≤1 := by
    by_contra! h
    obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp h
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hs := cube_size (e.sign h₂ (by decide : 0<3) a hj hi) (valroot v (by decide) (a.hx _ hj))
      (fun g => hn (a.hi hi hj g))
    have ht := cube_size (hi'.trans hj'.symm) (valroot v (by decide) (a.hy _ hj))
      (fun g => hn (a.hj hi hj g))
    have hx := pow_lt_pow_left₀ (e.smaller hi hj (fun g => hn (a.hj hi hj g))) zero_le
      (by decide : (2:ℕ)≠0)
    exact hx.ne (hs.trans ht.symm)
  have := cut (by decide : 0<3) a.hy
  have := hl 1
  have := hl (-1)
  omega

theorem ternary_iff (hv : v 3<1) (hh : 0<h) : Realizes v h 3 ↔ 3∣h ∧ 9≤h := by
  constructor
  · rintro ⟨P,F,hc,a,e⟩
    have hd := e.order_dvd Nat.prime_three (by simpa using hv) hh a (by omega)
    refine ⟨hd,?_⟩
    by_contra! hl
    have h₆ : h∣6 := by rcases (show h=3 ∨ h=6 by omega) with rfl|rfl <;> decide
    have ht := no_six hv (widen a hh (by decide : 0<6) h₆) e
    omega
  rintro ⟨⟨m,rfl⟩,hn⟩
  by_cases hm : 3∣m
  · exact (nine hv).widen (by decide) hh (Nat.mul_dvd_mul_left 3 hm)
  exact ternary_other hv (by omega) hm

end Residue
end HalfFan

end Directions.BandGap.Lift
