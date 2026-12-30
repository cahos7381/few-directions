module

public import Addenda.Results.JamisonRunner
public import Addenda.Counting.Critical28Scan
public import Addenda.Counting.Corona28RunnerSecond

/-!
# Critical product supports and their planar realizations

The input to the counting formula is the support alone. No candidate
set of generators or bound on their torsion is needed.
-/

@[expose] public section

noncomputable section
open Finset Complex

namespace Directions

open scoped Classical Pointwise
open Phase Corona Bands
variable {D T : Finset ℂ} {h k n : ℕ}

/-- Count by a chain of at most one plus the base-three logarithm of the size. -/
theorem jamison_critical_scan (ht : UnitSet T) (hr : RigidChoice T) (ho : Odd T.card) :
    Bands.Critical.count T=(catalogue T).card := Bands.Critical.count_correct ht hr ho

/-- Exact shape of a positive answer, including a price in the input size. -/
theorem jamison_critical_multiplicity (ht : UnitSet T) (hr : RigidChoice T)
    (hw : 2*k=T.card+1) (hp : 0<(catalogue T).card) :
    ∃ e j, Bands.Critical.RangeData T k e j := by
  obtain ⟨A,hA⟩ := card_pos.mp hp
  have f := (in_catalogue ht ⟨k-1,by omega⟩).mp hA
  rw [show k=A.card by have := f.width;omega]
  exact Bands.Critical.spectrum f hr

namespace Bands.Critical

theorem substantial (hk : 3≤k) : 2^(k-1)<(primitiveWords k).card := by
  suffices hp : 2^k≤(primitiveWords k).card+(2^(k-1)-1) by
    have hu : 0<(2:ℕ)^(k-1) := by positivity
    rw [show (2:ℕ)^k=2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at hp
    omega
  by_cases hl : k≤10
  · apply (reserve (by omega : 0<k)).trans
    apply Nat.add_le_add_left
    interval_cases k <;> decide
  apply (many_words (by omega : 0<k)).trans
  apply Nat.add_le_add_left
  have hm := power_slack (show 8≤k-2 by omega)
  have ha : k<2^(k-1-k/2) := by
    rw [show k-1-k/2=(k-2-1-(k-2)/2)+1 by omega,pow_succ]
    omega
  have hb := Nat.mul_lt_mul_of_pos_right ha (show 0<(2:ℕ)^(k/2) by positivity)
  rw [←pow_add,show k-1-k/2+k/2=k-1 by omega] at hb
  omega

end Bands.Critical

theorem jamison_critical_gap (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hk : 3≤k) (hs : ¬Punctured T k) :
    (catalogue T).card ≤ 2^(k/3+1) ∧
      2*(catalogue T).card * 2^(k-k/3-3) < (primitiveWords k).card := by
  have he := third_bound ht hr hw hs
  refine ⟨he,?_⟩
  by_cases hl : k-k/3≤3
  · rw [Nat.sub_eq_zero_of_le hl,pow_zero,mul_one]
    exact Critical.strict ht hr hw hk hs
  apply lt_of_le_of_lt _ (Critical.substantial hk)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he)).trans
  rw [mul_assoc,←pow_add,show k/3+1+(k-k/3-3)=k-2 by omega,
    mul_comm,←pow_succ,show k-2+1=k-1 by omega]

theorem jamison_strong_direction_bound (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=(2*k-1)*h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hs : ¬GridForm D k h) :
    (realizations D n).ncard ≤ 2^(k/3)*Bands.turns (k*h) h n := by
  obtain ⟨T,ht,hr,hd',hc⟩ := quotient_label hd hh he (by
    rw [hm];exact Nat.mul_pos (by omega) hh)
  have hq := Nat.mul_right_cancel hh (hm.symm.trans hc)
  rw [hd',grid_iff (by omega : 0<k) hh ht] at hs
  rw [hd']
  rw [hq] at hn hw
  have h₁ := (Critical.upper ht hr hh (by omega : 2*k=T.card+1) hn hw hs).trans
    (Nat.mul_le_mul_right _ (third_bound ht hr (by omega : 2*k=T.card+1) hs))
  rw [pow_succ,mul_right_comm] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (by decide : 0<2)

theorem jamison_strong_direction_gap (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=(2*k-1)*h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) (hs : ¬GridForm D k h) :
    (realizations D n).ncard * 2^(k-k/3-3) < (realizations (grid k h) n).ncard := by
  have h₁ := jamison_strong_direction_bound hd hh he hm hk hn hw hs
  by_cases hl' : k-k/3≤3
  · rw [Nat.sub_eq_zero_of_le hl',pow_zero,mul_one]
    exact lt_of_le_of_ne (direction_max hd hh he hm hk hn hw hl).1
      (mt (jamison_direction_unique hd hh he hm hk hn hw hl).mp hs)
  have h₂ := standard_many hh (by omega : 0<k) hn hw
  have hp := turns_positive hh (by omega) hl
  rw [grid_realizations (by omega : 0<k) hh]
  apply Nat.lt_of_mul_lt_mul_right
  refine lt_of_lt_of_le ?_ h₂
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right (Critical.substantial hk) hp)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)).trans
  rw [show k-1=k/3+(k-k/3-3)+2 by omega,pow_add,pow_add]
  exact le_of_eq (by ring)

end Directions

