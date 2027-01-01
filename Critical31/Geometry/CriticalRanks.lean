/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalBasic
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Ranks in a finite ordered set of real numbers. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

def idx (A : Finset ℝ) (x : ℝ) : ℕ := (A.filter (· < x)).card

def revIdx (A : Finset ℝ) (x : ℝ) : ℕ := (A.filter (x < ·)).card

theorem idx_add (hx : x ∈ A) : idx A x + revIdx A x + 1 = A.card := by
  have h : A.filter (fun a => ¬ a < x) = insert x (A.filter (x < ·)) := by
    ext y
    simp only [mem_filter,mem_insert,not_lt]
    constructor
    · rintro ⟨hy,h⟩
      exact h.eq_or_lt.imp Eq.symm (fun hh => ⟨hy,hh⟩)
    rintro (rfl|⟨h,h'⟩)
    · exact ⟨hx,le_rfl⟩
    exact ⟨h,h'.le⟩
  have hh := card_filter_add_card_filter_not (s:=A) (· < x)
  rw [h,card_insert_of_notMem (by simp),←add_assoc] at hh
  exact hh

theorem idx_lt (hx : x ∈ A) : idx A x < A.card := by
  have := idx_add hx
  omega

theorem idx_incr (hx : x ∈ A) (hy : x < y) : idx A x < idx A y := by
  apply card_lt_card
  exact ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hy⟩,
    fun hh => (mem_filter.mp (hh (mem_filter.mpr ⟨hx,hy⟩))).2.false⟩

theorem idx_iff (hx : x ∈ A) (hy : y ∈ A) : idx A x < idx A y ↔ x < y := by
  refine ⟨fun h => ?_,idx_incr hx⟩
  rcases lt_trichotomy x y with h'|rfl|h'
  · exact h'
  · exact h.false.elim
  exact (h.not_ge (idx_incr hy h').le).elim

theorem idx_inj (hx : x ∈ A) (hy : y ∈ A) (h : idx A x = idx A y) : x=y := by
  by_contra! hn
  exact hn.lt_or_gt.elim (fun h' => (idx_incr hx h').ne h) (fun h' => (idx_incr hy h').ne h.symm)

theorem pos_idx (A : Finset ℝ) (x : ℝ) : 0 < idx A x ↔ ∃ y ∈ A, y < x := by
  simp [idx,card_pos,Finset.Nonempty]

theorem exists_idx (hi : i < A.card) : ∃ x ∈ A, idx A x = i := by
  have hh : A.image (idx A) = range A.card := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => mem_range.mpr (idx_lt hx))
    rw [card_range,card_image_of_injOn (fun _a ha _b hb => idx_inj ha hb)]
  exact mem_image.mp (hh.symm ▸ mem_range.mpr hi)

def value (A : Finset ℝ) (i : ℕ) : ℝ :=
  if hi : i < A.card then (exists_idx hi).choose else 0

theorem value_spec (hi : i < A.card) : value A i ∈ A ∧ idx A (value A i) = i := by
  rw [value,dite_eq_left hi]
  exact (exists_idx hi).choose_spec

theorem value_mem (hi : i < A.card) : value A i ∈ A := (value_spec hi).1

theorem value_idx (hi : i < A.card) : idx A (value A i) = i := (value_spec hi).2

theorem idx_value (hx : x ∈ A) : value A (idx A x) = x :=
  idx_inj (value_mem (idx_lt hx)) hx (value_idx (idx_lt hx))

theorem value_lt (h : i < j) (hj : j < A.card) : value A i < value A j :=
  (idx_iff (value_mem (h.trans hj)) (value_mem hj)).mp
    (by rw [value_idx (h.trans hj),value_idx hj];exact h)

theorem card_near (A : Finset ℝ) (x : ℝ) (m : ℕ) :
    (A.filter fun y => |(idx A y:ℤ) - (idx A x:ℤ)| ≤ m).card ≤ 2*m+1 := by
  let f (y : ℝ) := (idx A y:ℤ) - (idx A x:ℤ)
  have hh : (Icc (-(m:ℤ)) m).card = 2*m+1 := by rw [Int.card_Icc];omega
  rw [←hh]
  apply card_le_card_of_injOn f
  · exact fun _ h => mem_Icc.mpr (abs_le.mp (mem_filter.mp h).2)
  intro a ha b hb he
  exact idx_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
    (Int.ofNat_inj.mp (sub_left_inj.mp he))

end Directions.Critical
