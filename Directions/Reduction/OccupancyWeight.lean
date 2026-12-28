module

public import Directions.Reduction.OccupancyAcross

/-!
# Weighted lines and the three projected levels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

/-- A direction budget dominates the mass on any one parallel line with at least two marks. -/
def capacity (V : Finset ℂ) (w M : ℂ → ℕ) :=
  ∀ d∈codes V, ∀ S ⊆ V, 2 ≤ S.card →
    (∀ x∈S, ∀ y∈S, det (axis d) x = det (axis d) y) → ∑ q∈S, w q ≤ M d

theorem same_level (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
    det (axis (code (x-y))) x = det (axis (code (x-y))) y := by
  obtain ⟨hu,he⟩ := axis_spec (code_sub_mem hx hy hne)
  exact level_eq hu hne he.symm

theorem pair_capacity (hm : capacity V w M) (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
    w x + w y ≤ M (code (x-y)) := by
  rw [← sum_pair hne]
  refine hm _ (code_sub_mem hx hy hne) _ (insert_subset hx (singleton_subset_iff.mpr hy))
    (card_pair hne).ge ?_
  intro a ha b hb
  simp only [mem_insert,mem_singleton] at ha hb
  have hh := same_level hx hy hne
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact hh | exact hh.symm | rfl

def middle (a b c : ℝ) := max (min a b) (min c (max a b))

theorem middle_rotate (a b c : ℝ) : middle a b c = middle b c a := by
  unfold middle
  grind

theorem middle_first {p q s : ℝ} (h : (q-p)*(s-p) ≤ 0) : middle p q s = p := by
  unfold middle
  by_cases hp : p ≤ q
  · by_cases hq : p ≤ s
    · have : p = q ∨ p = s := by
        by_contra! hn
        exact h.not_gt (mul_pos (sub_pos.mpr (lt_of_le_of_ne hp hn.1))
          (sub_pos.mpr (lt_of_le_of_ne hq hn.2)))
      grind
    grind
  have : p ≤ s := by
    by_contra! h'
    exact h.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_not_ge hp)) (sub_neg.mpr h'))
  grind

def midLevel (a b c d : ℂ) :=
  middle (det (axis d) a) (det (axis d) b) (det (axis d) c)

def midLine (V : Finset ℂ) (a b c d : ℂ) :=
  V.filter fun x => det (axis d) x = midLevel a b c d

theorem mid_rotate (V : Finset ℂ) (a b c d : ℂ) :
    midLine V a b c d = midLine V b c a d := by
  unfold midLine midLevel
  rw [middle_rotate]

def pay (V : Finset ℂ) (w : ℂ → ℕ) (a b c d x : ℂ) :=
  if 2 ≤ (midLine V a b c d).card ∧ x ∈ midLine V a b c d then w x else 0

end Occupancy
end Directions
