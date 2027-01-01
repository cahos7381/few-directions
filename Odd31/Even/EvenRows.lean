/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenRowOrbit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

variable {i j m n r : ℕ}

def shortRowMarks (r m n : ℕ) := insert 0 (arm (halves m n) ∪ row ((r+1)/2))

theorem short_row_marks (hr : 2 ≤ r) (hb : 3≤r ∨ 2≤m+n) (hex : ¬(r=3 ∧ m=1 ∧ n=0)) :
    MarkList (rowModel r m n) (shortRowMarks r m n) := by
  apply mark_doubled
  · exact union_subset_union (Subset.refl _) (image_mono _ (range_mono (by omega)))
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨_,mem_union_left _ hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,he⟩ := rowLeader m n (mem_range.mp hi)
    exact ⟨z,mem_union_right _ hz,he⟩
  intro F h x hm y hn he
  have hh := h.row_horizontal hb hex
  have hu : (F I).im ≠ 0 := by
    intro h₀
    apply h.det_ne
    simp [det,hh,h₀]
  rcases mem_union.mp hm with hm|hm <;> rcases mem_union.mp hn with hn|hn
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hn
    exact h.same_line (axis_of_rows _ _ _) ha hb' he
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    rw [h.smul] at he
    have hg := congrArg Complex.im he
    simp [hh,spoke] at hg
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    obtain ⟨b,_,rfl⟩ := mem_image.mp hn
    rw [h.outer_formula] at he
    have hg := congrArg Complex.im he
    simp [hh,hu] at hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  rw [h.outer_unique hr hh (mem_range.mp hi) (mem_range.mp hj) he]

theorem short_row_count (hr : 2 ≤ r) (hb : 3≤r ∨ 2≤m+n) (hex : ¬(r=3 ∧ m=1 ∧ n=0)) :
    orbitCount (rowModel r m n) = m+n+(r+1)/2+1 := by
  rw [(short_row_marks hr hb hex).count,shortRowMarks,mark_card (Pos.halves _ _) (positive_row _),
    halves_card,row_card]

end FamilyKey

end Directions.Critical
