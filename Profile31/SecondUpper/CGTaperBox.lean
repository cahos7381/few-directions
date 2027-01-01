/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Fixed.CGEasyBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Taper

/-! Coefficient boxes of growing widths. At each step exactly one
coordinate is widened by one. No freeness hypothesis on the powers
is needed in the volume calculation. -/

open Easy

variable {q : ℂ} {s n j i : ℕ}

def cap (s n : ℕ) := (s+1)^n * n.factorial

theorem cap_pos (s n : ℕ) : 0 < cap s n :=
  Nat.mul_pos (by positivity) (Nat.factorial_pos n)

def box (q : ℂ) (s j : ℕ) : ℕ → Finset ℂ
  | 0 => {0}
  | n+1 => tube (·+q^n) (box q s j n) (s*(n+1)+if n<j then 1 else 0)

theorem box_zero (q : ℂ) (hs : 1≤s) (j n : ℕ) : 0∈box q s j n := by
  induction n with
  | zero => simp [box]
  | succ n ih => exact tube_contains _ _ (by positivity) ih

theorem box_cap (q : ℂ) (s j n : ℕ) : (box q s j n).card ≤ cap s n := by
  induction n with
  | zero => simp [box,cap]
  | succ n ih =>
    rw [box]
    refine (tube_card ..).trans ?_
    calc
      _ ≤ ((s+1)*(n+1))*cap s n := Nat.mul_le_mul (by split <;> nlinarith) ih
      _ = cap s (n+1) := by rw [cap,cap,Nat.factorial_succ,pow_succ];ring

theorem saturated (q : ℂ) (s : ℕ) (hj : n≤j) :
    box q s j n=box q s n n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [box,box,ite_eq_left (show n<j by omega),ite_eq_left (by omega : n<n+1),
      ih (show n≤j by omega),ih (by omega : n≤n+1)]

theorem slide (q : ℂ) (n j : ℕ) :
    Function.Commute (·+q^n) (·+q^j) :=
  fun x => by ring

theorem shape (q : ℂ) (s : ℕ) (hj : j<n) :
    ∃ Y : Finset ℂ, box q s j n=tube (·+q^j) Y (s*(j+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [box]
    by_cases he : j=n
    · subst j
      rw [ite_eq_right (by omega : ¬n<n),add_zero]
      exact ⟨_,rfl⟩
    obtain ⟨Y,hy⟩ := ih (by omega)
    rw [hy,tube_commute (slide _ _ _)]
    exact ⟨_,rfl⟩

theorem grow (q : ℂ) (hs : 1≤s) (hj : j<n) :
    box q s (j+1) n=box q s j n ∪ (box q s j n).image (·+q^j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j=n
    · subst j
      rw [box,box,saturated q s (Nat.le_succ n),ite_eq_left (by omega : n<n+1),
        ite_eq_right (by omega : ¬n<n),add_zero]
      apply Subset.antisymm
      · rw [tube]
        exact union_subset_union (tube_contains _ _ (by positivity)) (Subset.refl _)
      exact union_subset (tube_step ..) (by rw [tube];exact subset_union_right)
    rw [box,box,ite_eq_right (show ¬n<j+1 by omega),ite_eq_right (show ¬n<j by omega),
      ih (by omega),tube_union,tube_image (slide _ _ _)]

theorem growth (q : ℂ) (hs : 1≤s) (hj : j<n) :
    (s*(j+1))*(box q s (j+1) n).card ≤ (s*(j+1)+1)*(box q s j n).card := by
  rw [grow q hs hj]
  obtain ⟨Y,hY⟩ := shape q s hj
  rw [hY]
  let A := tube (·+q^j) Y (s*(j+1))
  change s*(j+1)*(A ∪ A.image (·+q^j)).card ≤ (s*(j+1)+1)*A.card
  rw [←union_sdiff_self_eq_union]
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le ..))
  rw [Nat.mul_add,Nat.succ_mul]
  exact Nat.add_le_add_left (tube_boundary ..) _

def mass (q : ℂ) (s n : ℕ) := ∑ i∈range n, (box q s i n).card

theorem mass_pos (q : ℂ) (hs : 1≤s) (hn : 1≤n) : 0<mass q s n :=
  sum_pos (fun j _ => card_pos.mpr ⟨_,box_zero q hs j n⟩) ⟨0,mem_range.mpr hn⟩

theorem mass_le (q : ℂ) (s n : ℕ) : mass q s n ≤ n*cap s n := by
  apply le_trans (sum_le_sum fun j _ => box_cap q s j n)
  rw [sum_const,card_range,smul_eq_mul]

theorem telescope (q : ℂ) (hs : 1≤s) (hj : j≤n) :
    s*j*(box q s j n).card ≤ (s+1)*(∑ i∈range j, (box q s i n).card) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    linarith only [growth q hs (show j<n by omega),ih (by omega)]

end Directions.Critical.ComplexGap.Taper
