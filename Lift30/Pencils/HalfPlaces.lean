/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfTernary

/-!
# The maximum expansion size at every valuation and all orders attaining it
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
    {p h : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

def maximum (p : ℕ) : ℕ := if p=0 then 1 else if p=2 then 4 else if p=3 then 3 else 5

def allowed (p h : ℕ) : Prop :=
  if p=0 then True else if p=2 then 12∣h else if p=3 then 3∣h ∧ 9≤h else 6*p∣h

theorem characteristic [CharP (κ v) p] (n : ℕ) : v (n:ℂ)<1 ↔ p∣n := by
  rw [←CharP.cast_eq_zero_iff (κ v)]
  change _ ↔ (n:ResidueField v.valuationSubring)=0
  rw [←map_natCast (residue v.valuationSubring),residue_eq_zero_iff,v.mem_maximalIdeal_iff]
  simp

theorem one (v : Valuation ℂ Γ) (hn : ∃ q : Γ, 0<q ∧ q<1) (hh : 0<h) : Realizes v h 1 := by
  let F : Form := ⟨0,1,2,-1⟩
  let P : Finset (ℂ × ℂ) := {(1,1)}
  have ha (i : ℂ × ℂ) (hi : i∈P) : i=(1,1) := mem_singleton.mp hi
  refine ⟨P,F,card_singleton _,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun i hi j hj _ => (ha i hi).trans (ha j hj).symm
  · exact fun i hi j hj _ => (ha i hi).trans (ha j hj).symm
  · intro i hi;rw [ha i hi];exact one_mem_roots hh
  · intro i hi;rw [ha i hi];exact one_mem_roots hh
  · norm_num [Form.Proper,F]
  · norm_num [Form.Mixed,F]
  · intro i hi;rw [ha i hi];norm_num [Form.Holds,F]
  intro i hi
  obtain ⟨q,hq,hq'⟩ := hn
  refine ⟨q,hq,hq',?_⟩
  intro j hj;rw [ha i hi,ha j hj,sub_self,map_zero,mul_zero]

theorem Expands.place_bound (e : Expands v T X Y) (hh : 0<h) (a : Sample T X Y h F)
    (p : ℕ) [CharP (κ v) p] : T.card≤maximum p := by
  unfold maximum
  split
  · rename_i h₀
    subst p
    apply e.trivial hh a
    intro n hn
    have hu : v (n:ℂ)≤1 := natCast_mem v.valuationSubring _
    exact hu.eq_or_lt.resolve_right (fun h => hn.ne' ((zero_dvd_iff.mp ((characteristic n).mp h))))
  rename_i hp
  have hv := (characteristic (v:=v) p).mpr (dvd_refl p)
  split
  · rename_i he
    subst p
    exact e.dyadic_four (by simpa using hv) hh a.hx a.hy a.hi a.hj
  split
  · rename_i he
    subst p
    exact e.prime_bound Nat.prime_three hv (by decide) hh a.hx a.hy a.hi a.hj
  exact e.five hh a

theorem order_iff (v : Valuation ℂ Γ) (p : ℕ) [CharP (κ v) p] (hn : ∃ q : Γ, 0<q ∧ q<1) (hh : 0<h) :
    Realizes v h (maximum p) ↔ allowed p h := by
  unfold maximum allowed
  split_ifs with h₀ h₂ h₃
  · exact iff_true_intro (one v hn hh)
  · subst p
    exact dyadic_iff (by simpa using (characteristic (v:=v) (p:=2) 2).mpr (dvd_refl _)) hh
  · subst p
    exact ternary_iff (by simpa using (characteristic (v:=v) (p:=3) 3).mpr (dvd_refl _)) hh
  have hp := (CharP.char_is_prime_or_zero (κ v) p).resolve_right h₀
  exact five_iff hp ((characteristic (v:=v) p).mpr (dvd_refl p)) (by have := hp.two_le;omega) hh

theorem best (v : Valuation ℂ Γ) (p : ℕ) [CharP (κ v) p] (hn : ∃ q : Γ, 0<q ∧ q<1) :
    IsGreatest {j : ℕ | ∃ h : ℕ, 0<h ∧ Realizes v h j} (maximum p) := by
  constructor
  · by_cases hp : p=0
    · refine ⟨1,by decide,(order_iff v p hn (by decide)).mpr ?_⟩
      simp [allowed,hp]
    have hk : 0<12*p := by have := Nat.pos_of_ne_zero hp;positivity
    refine ⟨12*p,hk,(order_iff v p hn hk).mpr ?_⟩
    unfold allowed
    split_ifs
    · exact dvd_mul_right _ _
    · omega
    exact ⟨2,by ring⟩
  rintro j ⟨h,hh,P,F,hc,a,e⟩
  rw [←hc]
  exact e.place_bound hh a p

theorem empty_value_group (e : Expands v T X Y) (hn : ¬∃ q : Γ, 0<q ∧ q<1) : T=∅ := by
  by_contra he
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp he
  obtain ⟨q,hq,hq',_⟩ := e _ hi
  exact hn ⟨q,hq,hq'⟩

end Residue
end HalfFan

end Directions.BandGap.Lift
