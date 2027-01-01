/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCBase
public import Lehmer31.ComplexPacking.CGPairs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! The potential of a finite sample counts neighbours logarithmically.
Neither a metric nor a partition of the sample is required. -/

open Real

variable {A B : Finset ℂ} {U V : ℂ → Prop} {x : ℂ}

def hood (A : Finset ℂ) (U : ℂ → Prop) (x : ℂ) := A.filter fun y => U (y-x)
def volume (A : Finset ℂ) (U : ℂ → Prop) (x : ℂ) : ℝ := (hood A U x).card
def energy (A : Finset ℂ) (U : ℂ → Prop) := ∑ x∈A, log (volume A U x)

theorem member {y : ℂ} : y∈hood A U x ↔ y∈A ∧ U (y-x) := mem_filter

theorem vol_nonneg (A : Finset ℂ) (U : ℂ → Prop) (x : ℂ) : 0≤volume A U x := by
  unfold volume
  positivity

theorem vol_upper (A : Finset ℂ) (U : ℂ → Prop) (x : ℂ) : volume A U x ≤ (A.card:ℝ) :=
  Nat.cast_le.mpr (card_le_card (filter_subset ..))

theorem vol_one (hu : U 0) (hx : x∈A) : 1≤volume A U x := by
  have hh : (hood A U x).Nonempty := ⟨x,member.mpr ⟨hx,by rwa [sub_self]⟩⟩
  unfold volume
  exact_mod_cast card_pos.mpr hh

theorem vol_pos (hu : U 0) (hx : x∈A) : 0<volume A U x := zero_lt_one.trans_le (vol_one hu hx)

theorem vol_mono (h : A⊆B) (U : ℂ → Prop) (x : ℂ) : volume A U x ≤ volume B U x :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

theorem energy_mono (hu : U 0) (h : A⊆B) : energy A U ≤ energy B U := by
  apply (sum_le_sum (s:=A) fun x hx => log_le_log (vol_pos hu hx) (vol_mono h _ _)).trans
  exact sum_le_sum_of_subset_of_nonneg h fun _ hx _ => log_nonneg (vol_one hu hx)

theorem vol_diff (h : A⊆B) (U : ℂ → Prop) (x : ℂ) :
    volume B U x = volume A U x + volume (B \ A) U x := by
  have he : hood (B \ A) U x = hood B U x \ hood A U x := by
    ext z
    rw [member,Finset.mem_sdiff,Finset.mem_sdiff,member,member]
    tauto
  unfold volume
  have hm : hood A U x ⊆ hood B U x := filter_subset_filter _ h
  rw [he,card_sdiff_of_subset hm,Nat.cast_sub (card_le_card hm)]
  ring

theorem transpose (A B : Finset ℂ) (h : ∀ x, U x → U (-x)) (f : ℂ → ℝ) :
    (∑ x∈A, volume B U x * f x) = ∑ y∈B, ∑ x∈hood A U y, f x := by
  have he (x y : ℂ) : U (y-x) ↔ U (x-y) :=
    ⟨fun hx => by simpa using h _ hx,fun hx => by simpa using h _ hx⟩
  simp only [volume,hood,card_filter,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,he]

end LocalSize

end ComplexGap

end Directions.Critical
