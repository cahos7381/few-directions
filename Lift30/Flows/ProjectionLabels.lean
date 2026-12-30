/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionRaw
public import Lift30.Flows.SplitBoard

/-!
# Time labels and genuine slopes in the refined block
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Grid Escape28.Clock

variable {P : Finset ℂ} {x y : ℂ} {t : ℝ} {j l : ℤ}

def first (P : Finset ℂ) := Raw.first P * slots P

def count (P : Finset ℂ) := Raw.count P * slots P

def valid (P : Finset ℂ) (j : ℤ) := 0 ≤ j ∧ j < count P

def column (P : Finset ℂ) (j : ℤ) := first P + min j.toNat (count P)

def physical (P : Finset ℂ) (j : ℤ) : ℤ := ((j.toNat / slots P : ℕ) : ℤ)

def time (P : Finset ℂ) (j : ℤ) : ℝ := Raw.time P (physical P j)

theorem count_le {B : ℕ} (h : LineBound P B) :
    count P ≤ (codes P).card * (2*B+1) :=
  Nat.mul_le_mul (Raw.count_le P) (slots_le h)

theorem column_eq (hj : valid P j) : column P j = first P + j.toNat := by
  unfold column
  rw [min_eq_left (show j.toNat ≤ count P by obtain ⟨_,_⟩ := hj; omega)]

theorem column_succ (hj : valid P j) : column P (j+1) = column P j + 1 := by
  unfold column
  obtain ⟨_,_⟩ := hj
  omega

theorem column_fixed (hj : ¬valid P j) : column P (j+1) = column P j := by
  unfold column
  unfold valid at hj
  omega

theorem physical_valid (hj : valid P j) : Raw.valid P (physical P j) := by
  refine ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul (slots_pos P)).mpr ?_)⟩
  change j.toNat < count P
  obtain ⟨_,_⟩ := hj
  omega

theorem physical_column (hj : valid P j) :
    Raw.column P (physical P j) = column P j / slots P := by
  rw [Raw.column_eq (physical_valid hj),column_eq hj,first,mul_comm _ (slots P),
    Nat.mul_add_div (slots_pos P)]
  rw [physical,Int.toNat_natCast]

theorem bounded (P : Finset ℂ) (j : ℤ) : |time P j| ≤ 1 :=
  Raw.bounded _ _

theorem increasing (hj : valid P j) (hl : valid P l) (he : j ≤ l) :
    time P j ≤ time P l := by
  have hp : physical P j ≤ physical P l :=
    Int.ofNat_le.mpr (Nat.div_le_div_right (Int.toNat_le_toNat he))
  rcases hp.eq_or_lt with h|h
  · unfold time
    rw [h]
  exact (Raw.strict (physical_valid hj) (physical_valid hl) h).le

theorem strict (hj : valid P j) (hl : valid P l) (he : j + (slots P : ℤ) ≤ l) :
    time P j < time P l := by
  apply Raw.strict (physical_valid hj) (physical_valid hl)
  apply Int.ofNat_lt.mpr
  have hh := Nat.lt_mul_div_succ l.toNat (slots_pos P)
  rw [mul_add,mul_one,mul_comm (slots P)] at hh
  apply (Nat.div_lt_iff_lt_mul (slots_pos P)).mpr
  have := hj.1
  omega

theorem apart (hj : valid P j) (hl : valid P l) (he : (slots P:ℤ) ≤ |j-l|) :
    time P j ≠ time P l := by
  rw [le_abs] at he
  rcases he with h|h
  · exact (strict hl hj (by omega)).ne'
  exact (strict hj hl (by omega)).ne

theorem edge_time (hj : valid P j) (he : Event P (column P j) x y) :
    time P j = slope x y := by
  apply Raw.edge_time (physical_valid hj)
  rw [physical_column hj]
  exact he.base

theorem inside {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
    (h : |slope x y| ≤ 1) :
    ∃ j, valid P j ∧ Event P (column P j) x y := by
  have he : Event P (moment P x y) x y := ⟨hx,hy,hne,rfl⟩
  have hh : Raw.first P ≤ tick P x y ∧ tick P x y < Raw.first P + Raw.count P :=
    (Raw.rank_range he.mem).mpr h
  rw [he.base.at_tick, Nat.le_div_iff_mul_le (slots_pos P),
    Nat.div_lt_iff_lt_mul (slots_pos P),add_mul] at hh
  change first P ≤ moment P x y ∧ moment P x y < first P + count P at hh
  let j : ℤ := (moment P x y:ℤ)-first P
  have hj : valid P j := by unfold j valid; omega
  refine ⟨j,hj,?_⟩
  rw [show column P j = moment P x y by rw [column_eq hj]; unfold j; omega]
  exact he

end Directions.BandGap.Lift.Rank.Projection

