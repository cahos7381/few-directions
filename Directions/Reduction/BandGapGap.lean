module

public import Directions.Reduction.BandGapGrowth

/-!
# Find a horizontal gap after discarding a small fraction of the points
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions

namespace BandGap

variable {α : Type*} {T W D : Finset α} {x y : α} {r s : ℝ}

variable {a : ℕ} {g l : ℝ}

def slot (D : Finset α) (f : α → ℝ) (l g : ℝ) (j : ℕ) :=
  D.filter fun x => l + (j:ℝ) * g ≤ f x ∧ f x < l + (j:ℝ) * g + g

theorem small_slot (ha : 0 < a) (hg : 0 < g) (D : Finset α) (f : α → ℝ) (l : ℝ) :
    ∃ j < a, a * (slot D f l g j).card ≤ D.card := by
  have hs : ((↑(range a)) : Set ℕ).PairwiseDisjoint (slot D f l g) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨hi,hii⟩ := (mem_filter.mp hx).2
    obtain ⟨hj,hjj⟩ := (mem_filter.mp hx').2
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [mul_le_mul_of_nonneg_right h' hg.le]
    · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [mul_le_mul_of_nonneg_right h' hg.le]
  have hc : (range a).biUnion (slot D f l g) ⊆ D := by
    intro x hx
    obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).1
  have hsum := card_le_card hc
  rw [card_biUnion hs] at hsum
  obtain ⟨j,hj,hl⟩ := exists_min_image (range a)
    (fun i => (slot D f l g i).card) ⟨0,mem_range.mpr ha⟩
  refine ⟨j,mem_range.mp hj,?_⟩
  have hlo : ∑ _i ∈ range a, (slot D f l g j).card ≤
      ∑ i ∈ range a, (slot D f l g i).card := sum_le_sum hl
  simpa using hlo.trans hsum

theorem gap (ha : 0 < a) (hg : 0 < g) (D : Finset α) (f : α → ℝ)
    (hleft : ∃ x ∈ D, f x < l) (hright : ∃ y ∈ D, l + (a:ℝ) * g ≤ f y) :
    ∃ X ⊆ D, ∃ Y ⊆ D, X.Nonempty ∧ Y.Nonempty ∧
      (1 - (a:ℝ)⁻¹) * D.card ≤ (X.card : ℝ) + Y.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, g ≤ f y - f x := by
  obtain ⟨j,hj,hsmall⟩ := small_slot ha hg D f l
  let b := l + (j : ℝ) * g
  let X := D.filter fun x => f x < b
  let Y := D.filter fun y => b + g ≤ f y
  refine ⟨X,filter_subset _ _,Y,filter_subset _ _,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,hxl⟩ := hleft
    exact ⟨x,mem_filter.mpr ⟨hx,lt_of_lt_of_le hxl (le_add_of_nonneg_right (by positivity))⟩⟩
  · obtain ⟨y,hy,hyr⟩ := hright
    have h' : (j:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    refine ⟨y,mem_filter.mpr ⟨hy,?_⟩⟩
    unfold b
    linarith [mul_le_mul_of_nonneg_right h' hg.le]
  · have hsub : D ⊆ X ∪ Y ∪ slot D f l g j := by
      intro z hz
      rcases lt_or_ge (f z) b with h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
      rcases lt_or_ge (f z) (b+g) with h'|h'
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,h,h'⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h'⟩))
    have hc : D.card ≤ X.card + Y.card + (slot D f l g j).card :=
      le_trans (card_le_card hsub) ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have hc' : (D.card:ℝ) ≤ X.card + Y.card + (slot D f l g j).card := by exact_mod_cast hc
    have hs : ((slot D f l g j).card:ℝ) ≤ (a:ℝ)⁻¹ * D.card := by
      rw [le_inv_mul_iff₀ (by positivity : (0:ℝ) < a)]
      exact_mod_cast hsmall
    linarith
  · intro x hx y hy
    linarith [(mem_filter.mp hx).2,(mem_filter.mp hy).2]

end BandGap

end Directions
