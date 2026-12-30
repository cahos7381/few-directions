/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfEquidistant

/-!
# Valuation criteria for prime powers and a maximal sample
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

open IsLocalRing

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {p h k j : ℕ} {x y u z w : ℂ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

theorem residue_characteristic (hp : p.Prime) (hv : v (p:ℂ)<1) : CharP (κ v) p := by
  rw [CharP.charP_iff_prime_eq_zero hp]
  change (p:ResidueField v.valuationSubring)=0
  rw [←map_natCast (residue v.valuationSubring),residue_eq_zero_iff,v.mem_maximalIdeal_iff]
  simpa using hv

theorem prime_close (hp : p.Prime) (hv : v (p:ℂ)<1) (hx : x^(p^k)=1) : v (x-1)<1 := by
  let : Fact (p.Prime) := ⟨hp⟩
  let := residue_characteristic hp hv
  have hh : 0<p^k := pow_pos hp.pos _
  have hn := valroot v hh ((mem_roots hh).mpr hx)
  rw [←red_eq hn.le (map_one v).le,red_one,←sub_eq_zero,←pow_eq_zero_iff hh.ne',
    sub_pow_char_pow _ _ _ (p:=p),←red_pow hn,hx,red_one,one_pow,sub_self]

theorem Expands.order_limit (e : Expands v T X Y) (hh : 0<h) (a : Sample T X Y h F)
    (ht : 1<T.card) : v (h:ℂ)<1 := by
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp ht
  have hx : X i/X j∈roots h := by
    rw [mem_roots hh,div_pow,(mem_roots hh).mp (a.hx _ hi),(mem_roots hh).mp (a.hx _ hj),div_one]
  apply kernel_order hh hx
  · intro he
    exact hn (a.hi hi hj ((div_eq_one_iff_eq (unit_ne (roots_unit hh (a.hx _ hj)))).mp he))
  exact vratio (valroot _ hh (a.hx _ hj)) (e.close (fun _ h => valroot v hh (a.hy _ h)) hi hj)

theorem Expands.order_dvd (e : Expands v T X Y) (hp : p.Prime) (hv : v (p:ℂ)<1)
    (hh : 0<h) (a : Sample T X Y h F) (ht : 1<T.card) : p∣h := by
  by_contra h
  exact hv.ne (coprime_unit (hp.coprime_iff_not_dvd.mpr h) (e.order_limit hh a ht))

theorem Expands.trivial (e : Expands v T X Y) (hh : 0<h) (a : Sample T X Y h F)
    (hu : ∀ n : ℕ,0<n → v (n:ℂ)=1) : T.card≤1 := by
  by_contra! h
  exact (e.order_limit hh a h).ne (hu _ hh)

theorem widen (a : Sample T X Y h F) (hh : 0<h) (hj : 0<j) (hd : h∣j) :
    Sample T X Y j F := by
  have he {x : ℂ} (hx : x∈roots h) : x∈roots j := by
    rw [mem_roots hj]
    obtain ⟨k,rfl⟩ := hd
    rw [pow_mul,(mem_roots hh).mp hx,one_pow]
  exact ⟨a.hi,a.hj,fun _ h => he (a.hx _ h),fun _ h => he (a.hy _ h),a.proper,a.mixed,a.holds⟩

def Realizes (v : Valuation ℂ Γ) (h j : ℕ) : Prop :=
  ∃ (P : Finset (ℂ × ℂ)) (F : Form), P.card=j ∧
    Sample P Prod.fst Prod.snd h F ∧ Expands v P Prod.fst Prod.snd

theorem Realizes.widen (a : Realizes v h k) (hh : 0<h) (hj : 0<j) (hd : h∣j) : Realizes v j k := by
  obtain ⟨P,F,hc,hf,e⟩ := a
  exact ⟨P,F,hc,Residue.widen hf hh hj hd,e⟩

theorem five_prime (hp : p.Prime) (hv : v (p:ℂ)<1) (hp' : 3<p) : Realizes v (6*p) 5 := by
  have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hu := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hc : Nat.Coprime 6 p := by
    rw [show 6=2*3 by decide]
    exact Nat.Coprime.mul_left
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp')).symm
  generalize Complex.exp _=u at hu
  generalize Complex.exp _=w at hw
  have hu' : v (u-1)<1 := prime_close hp hv (k:=1) (by rw [pow_one];exact hu.pow_eq_one)
  have s : Seed v w u u p :=
    ⟨hw,hp.pos,hc,(mem_roots hp.pos).mpr hu.pow_eq_one,hu.ne_one hp.one_lt,hu',Or.inl rfl⟩
  exact ⟨_,_,s.size,s.sample,s.expands⟩

end Residue
end HalfFan

end Directions.BandGap.Lift
