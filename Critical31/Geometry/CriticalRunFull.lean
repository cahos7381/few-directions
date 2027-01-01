/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRunBoth

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The middle row of a complete run is centrally symmetric. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

structure CompleteRun (P : Finset ℂ) (j : ℕ) : Prop where
  front : Front P
  run : Run P j
  len : 3 ≤ j
  all : ∀ t ∈ spokes P, 0 ≤ t ∧ t ≤ j

theorem Run.integer (h : Run P j) (ht : t ∈ spokes P) (hl : 0 ≤ t) (hu : t ≤ j) :
    ∃ i : ℕ, i ≤ j ∧ t = i := by
  induction j with
  | zero => exact ⟨0,le_rfl,hu.antisymm (by simpa)⟩
  | succ j ih =>
    rcases le_or_gt t (j:ℝ) with he|he
    · obtain ⟨i,hi,rfl⟩ := ih (h.start (by omega)) he
      exact ⟨i,by omega,rfl⟩
    exact ⟨j+1,le_rfl,hu.antisymm (by simpa using (h.steps j (by omega)).next t ht he)⟩

namespace CompleteRun

variable (h : CompleteRun P j)
include h

theorem first_value : value (spokes P) 0 = 0 := by
  have he : idx (spokes P) 0 = 0 := card_filter_eq_zero_iff.mpr (fun t ht => (h.all t ht).1.not_gt)
  exact he ▸ idx_value h.run.first_unit.1.spoke_mem

theorem last_value : value (spokes P) (Front.last P) = j := by
  have hh := (h.run.row j le_rfl).1.spoke_mem
  have he : revIdx (spokes P) j = 0 :=
    card_filter_eq_zero_iff.mpr (fun t ht => (h.all t ht).2.not_gt)
  have := idx_add hh
  have := h.front.last_succ
  rw [show Front.last P = idx (spokes P) j by omega,idx_value hh]

theorem exterior_small :
    idx (angles P) 0 + revIdx (angles P) j ≤ 2 * (radii P 1).card := by
  have hh := h.front.fixed h.front.last_lt
  have ht := h.front.angles_bound
  have he : Front.total P (spokes P).card =
      Front.total P (Front.last P) + Front.mass P (Front.last P) := by
    rw [←Front.total_succ,h.front.last_succ]
  rw [he] at ht
  unfold Front.potential at hh
  unfold Front.mass at hh ht
  rw [h.first_value,h.last_value,h.run.first_unit.1.card,(h.run.row j le_rfl).1.card,
    show Front.total P 0 = 0 by simp [Front.total]] at hh
  rw [h.last_value,(h.run.row j le_rfl).1.card] at ht
  have := idx_add (h.front.along (h.run.row j le_rfl).1.spoke_mem)
  omega

theorem left_small : idx (angles P) 0 ≤ (radii P 1).card := by
  have hh := h.exterior_small
  by_cases he : (radii P 1).Nonempty
  · have hv := h.front.right_nonempty (h.run.row j le_rfl).1.spoke_mem he
    rw [(h.run.row j le_rfl).1.card] at hv
    omega
  rw [not_nonempty_iff_eq_empty.mp he,card_empty] at hh ⊢
  omega

theorem left_exact :
    (angles P).filter (· < 0) = (radii P 1).image Neg.neg := by
  symm
  apply eq_of_subset_of_card_le
  · apply image_subset_iff.mpr
    intro x hx
    have ht := chord_axis (radii_mem one_ne_zero hx) (upper_mem h.run.first_unit.1.one)
      one_ne_zero
    rw [div_one,zero_sub] at ht
    exact mem_filter.mpr ⟨ht,neg_neg_of_pos (radii_pos one_ne_zero hx)⟩
  rw [card_image_of_injective _ neg_injective]
  exact h.left_small

theorem left_mem (ht : t ∈ angles P) (hl : t < 0) : -t ∈ radii P 1 := by
  have hh : t ∈ (angles P).filter (· < 0) := mem_filter.mpr ⟨ht,hl⟩
  rw [h.left_exact] at hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  simpa

theorem symmetric : radii P (-1) = radii P 1 := by
  apply eq_of_subset_of_card_le _ (radii_balance h.front.bal one_ne_zero).ge
  intro x hx
  have hx' := radii_mem (neg_ne_zero.mpr one_ne_zero) hx
  have hh := lower_mem h.run.first_unit.minus
  rw [smul_neg,←neg_smul] at hx' hh
  have ht := chord_axis hx' hh (neg_ne_zero.mpr one_ne_zero)
  rw [neg_div_neg_eq,div_one,zero_sub] at ht
  simpa using h.left_mem ht (neg_neg_of_pos (radii_pos (neg_ne_zero.mpr one_ne_zero) hx))

end CompleteRun

end Directions.Critical
