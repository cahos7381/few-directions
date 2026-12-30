/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionTriangles

/-!
# A strictly increasing auxiliary clock on a refined finite sweep

The perturbation depends only on the finite set. Its size relative to
every nonzero physical gap is at most the reciprocal of the label count.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

variable {P : Finset ℂ} {a b : ℤ}

theorem exists_tick (P : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : ℤ, valid P i → valid P j → time P i < time P j →
      δ / (time P j - time P i) ≤ 1 / ((count P:ℝ) + 1) := by
  let f (w : ℤ × ℤ) := time P w.2 - time P w.1
  let L := (labels P ×ˢ labels P).filter (fun w => 0 < f w)
  by_cases h : L.Nonempty
  · obtain ⟨w,hw,hm⟩ := L.exists_min_image f h
    have hw' : 0 < f w := (mem_filter.mp hw).2
    refine ⟨f w / ((count P:ℝ)+1),by positivity,?_⟩
    intro i j hi hj he
    have hh : f w ≤ time P j - time P i := hm (i,j) (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_labels.mpr hi,mem_labels.mpr hj⟩,sub_pos.mpr he⟩)
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_one (sub_pos.mpr he)).mpr hh) (by positivity)
  refine ⟨1,one_pos,?_⟩
  intro i j hi hj he
  exact (h ⟨(i,j),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_labels.mpr hi,mem_labels.mpr hj⟩,sub_pos.mpr he⟩⟩).elim

def spacing (P : Finset ℂ) := (exists_tick P).choose

theorem spacing_pos (P : Finset ℂ) : 0 < spacing P := (exists_tick P).choose_spec.1

theorem spacing_bound (ha : valid P a) (hb : valid P b) (he : time P a < time P b) :
    spacing P / (time P b - time P a) ≤ 1 / ((count P:ℝ) + 1) :=
  (exists_tick P).choose_spec.2 a b ha hb he

def resolved (P : Finset ℂ) (j : ℤ) := time P j + (j:ℝ) * spacing P

theorem resolved_strict (ha : valid P a) (hb : valid P b) (he : a < b) :
    resolved P a < resolved P b :=
  add_lt_add_of_le_of_lt (increasing ha hb he.le)
    (mul_lt_mul_of_pos_right (Int.cast_lt.mpr he) (spacing_pos P))

end Directions.BandGap.Lift.Rank.Projection
