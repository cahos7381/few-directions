/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridProfile
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! A direct description of the heights of lattice points on the
normalized parabola, with arbitrary truncation at the vertex. -/

/-- Positive integer parameters in increasing order, beginning at one. -/
def positive (j : ℕ) : ℤ := (3*(j:ℤ)+3)/2

/-- 0, 1, 2, 5, 7, 12, ... in increasing order. -/
def level (j : ℕ) : ℤ := height (positive j) / 6

@[simp] theorem level_zero : level 0 = 0 := by decide
@[simp] theorem level_one : level 1 = 1 := by decide
@[simp] theorem positive_zero : positive 0 = 1 := by decide

theorem positive_ge (j : ℕ) : 1 ≤ positive j := by unfold positive;omega

theorem positive_succ (j : ℕ) :
    positive j+1 ≤ positive (j+1) ∧ positive (j+1) ≤ positive j+2 := by
  unfold positive
  omega

theorem positive_two (j : ℕ) : positive (j+2) = positive j+3 := by
  unfold positive
  omega

theorem positive_mono : StrictMono positive :=
  strictMono_nat_of_lt_succ fun j => (positive_succ j).1

theorem height_pos (j : ℕ) : height (positive j) = 6*level j := by
  have hh : (3:ℤ) ∣ positive j ∨ (3:ℤ) ∣ positive j-1 := by
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h
    · right
      exact ⟨j/2,by unfold positive;omega⟩
    · left
      exact ⟨(j+1)/2,by unfold positive;omega⟩
  exact (Int.mul_ediv_cancel' (six_height hh)).symm

theorem level_step (j : ℕ) :
    level j+1 ≤ level (j+1) ∧ level (j+1) ≤ level j + (j:ℤ)+1 := by
  have h := height_pos j
  have h' := height_pos (j+1)
  have hs := positive_succ j
  unfold height at h h'
  rcases (show positive (j+1) = positive j+1 ∨ positive (j+1) = positive j+2 by omega) with he|he
  · rw [he] at h'
    have hb : 1 ≤ positive j ∧ 2*positive j ≤ 3*(j:ℤ)+3 := by unfold positive;omega
    constructor <;> nlinarith
  · rw [he] at h'
    have hb : 1 ≤ positive j ∧ 2*positive j ≤ 3*(j:ℤ)+2 := by
      unfold positive at *
      omega
    constructor <;> nlinarith

theorem level_mono : StrictMono level :=
  strictMono_nat_of_lt_succ fun j => (level_step j).1

theorem level_ge (j : ℕ) : (j:ℤ) ≤ level j := by
  induction j with
  | zero => simp
  | succ j ih => have := level_step j;omega

theorem level_two (j : ℕ) : level (j+2) = level j + positive j + 1 := by
  have h := height_pos j
  have h' := height_pos (j+2)
  rw [positive_two] at h'
  unfold height at h h'
  nlinarith

/-- Every translated block has at least the initial span. -/
theorem span (i h : ℕ) : level i + level h ≤ level (i+h) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => simp
    | 1 => rw [level_one,Nat.add_comm 1];have := level_step h;omega
    | i+2 =>
      have he := ih i (by omega)
      have hm := positive_mono.monotone (Nat.le_add_right i h)
      rw [show i+2+h = i+h+2 by omega,level_two,level_two]
      omega

/-- Starting at or above the third level costs an extra level
once the block contains at least three levels. -/
theorem span_extra (i h : ℕ) (hi : 2 ≤ i) (hh : 2 ≤ h) :
    level i + level (h+1) ≤ level (i+h) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  rw [hj,Nat.add_comm 2 j,show j+2+h = j+h+2 by omega,level_two,level_two]
  have hp : positive j+(h:ℤ)+1 ≤ positive (j+h) := by unfold positive;omega
  have := span j h
  have := level_step h
  omega

/-- The first level at least t, even for negative thresholds. -/
theorem reached (t : ℤ) : ∃ j, t ≤ level j :=
  ⟨t.toNat, le_trans (by omega) (level_ge _)⟩

def cut (t : ℤ) : ℕ := Nat.find (reached t)

theorem cut_le {t : ℤ} {j : ℕ} : cut t ≤ j ↔ t ≤ level j :=
  ⟨fun h => le_trans (Nat.find_spec (reached t)) (level_mono.monotone h),
   Nat.find_min' (reached t)⟩

theorem lt_cut {t : ℤ} {j : ℕ} : j < cut t ↔ level j < t := by
  rw [← not_le,cut_le,not_le]

/-- The number of generalized pentagonal levels up to N inclusive. -/
def count (N : ℕ) : ℕ := cut ((N:ℤ)+1)

theorem count_le {N j : ℕ} : count N ≤ j ↔ (N:ℤ) < level j := cut_le

theorem lt_count {N j : ℕ} : j < count N ↔ level j ≤ (N:ℤ) := by
  rw [← not_le,count_le,not_lt]

theorem count_pos (N : ℕ) : 0 < count N := lt_count.mpr (by simp)

theorem count_ge {N : ℕ} (h : 1000 ≤ N) : 32 ≤ count N := by
  have he : level 31 = 376 := by decide
  have : 31 < count N := lt_count.mpr (by omega)
  omega

theorem level_upper (j : ℕ) : 8*level j ≤ 3*((j:ℤ)+1)^2 := by
  have he := height_pos j
  unfold height at he
  have hp : 1 ≤ positive j ∧ 2*positive j ≤ 3*(j:ℤ)+3 := by unfold positive;omega
  have hs := sq_le_sq' (show -(3*(j:ℤ)+3) ≤ 2*positive j by omega) hp.2
  nlinarith

theorem count_large {N : ℕ} (h : 1000 ≤ N) : Large N (2*count N) := by
  have hn : (N:ℤ) < level (count N) := count_le.mp le_rfl
  have hc : 32 ≤ (count N:ℤ) := by exact_mod_cast count_ge h
  have hl := level_upper (count N)
  unfold Large
  have : 10*(N:ℤ) < (2*(count N:ℤ))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ (count N:ℤ) by omega)]
  exact_mod_cast this

theorem horizontal_fit {N : ℕ} (h : 25 ≤ N) {j : ℕ} (hj : j < count N) :
    2*positive j-1 ≤ (N:ℤ) := by
  have he := height_pos j
  have hv := lt_count.mp hj
  have hn : 25 ≤ (N:ℤ) := by omega
  unfold height at he
  apply le_of_sq_le_sq _ (Int.natCast_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (N:ℤ)+1 by omega)]

/-- The two parameters at each integral height. -/
def pair (z : ℕ × Bool) : ℤ := if z.2 then positive z.1 else 1-positive z.1

theorem pair_height (z : ℕ × Bool) : height (pair z) = 6*level z.1 := by
  rw [← height_pos]
  unfold pair
  split
  · rfl
  · unfold height;ring

theorem pair_injective : Function.Injective pair := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hd := congrArg height he
  rw [pair_height,pair_height] at hd
  have h' : i=j := level_mono.injective (by dsimp at hd;omega)
  subst j
  have hi := positive_ge i
  cases a <;> cases b <;> simp [pair] at * <;> omega

theorem positive_exists {s : ℤ} (hs : 1 ≤ s) (hd : (6:ℤ) ∣ height s) :
    ∃ j, positive j = s := by
  have h : (3:ℤ) ∣ s*(s-1) := (show (3:ℤ) ∣ 6 by decide).trans hd
  rcases Int.prime_three.dvd_or_dvd h with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨(2*k-1).toNat,by unfold positive;omega⟩
  · exact ⟨(2*k).toNat,by unfold positive;omega⟩

theorem pair_exists {s : ℤ} (hd : (6:ℤ) ∣ height s) :
    ∃ z : ℕ × Bool, pair z = s := by
  by_cases hs : 1 ≤ s
  · obtain ⟨j,hj⟩ := positive_exists hs hd
    exact ⟨(j,true),hj⟩
  have hh : height (1-s) = height s := by unfold height;ring
  obtain ⟨j,hj⟩ := positive_exists (s:=1-s) (by omega) (hh.symm ▸ hd)
  exact ⟨(j,false),by simp [pair,hj]⟩

end Directions.Grid
