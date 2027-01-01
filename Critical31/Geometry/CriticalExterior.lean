/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFront

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Closing the exterior gap through the horizontal direction. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace Front

def externalRatios (P : Finset ℂ) (x y : ℝ) :=
  insert 1 ((((angles P).filter (· < x)) ∪ ((angles P).filter (y < ·))).image
    fun z => (z-x)/(z-y))

theorem outside_card (P : Finset ℂ) (x y : ℝ) :
    (externalRatios P x y).card ≤ idx (angles P) x + revIdx (angles P) y + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (card_union_le ..)) _)

theorem outside_hit (hl : x < y) (ha : a ∈ upper P x) (hb : b ∈ upper P y) :
    b/a ∈ externalRatios P x y := by
  have hp := upper_pos ha
  have hq := upper_pos hb
  by_cases he : a = b
  · rw [he,div_self hq.ne']
    exact mem_insert_self ..
  have hn : (a • spoke x).im ≠ (b • spoke y).im := by simpa [spoke]
  let z := (a*x - b*y)/(a-b)
  have hz : z ∈ angles P := mem_angles.mpr ⟨_,upper_mem ha,_,upper_mem hb,hn,
    by simp [angle,spoke,z]⟩
  have he' : z * (a-b) = a*x - b*y := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
  have ho : z < x ∨ y < z := by
    rcases Ne.lt_or_gt he with h|h
    · right
      apply lt_of_mul_lt_mul_right _ (sub_pos.mpr h).le
      nlinarith
    left
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr h).le
    nlinarith
  have hy : z ≠ y := ho.elim (fun h => (h.trans hl).ne) (fun h => h.ne')
  apply mem_insert_of_mem
  apply mem_image.mpr
  refine ⟨z,?_,?_⟩
  · exact ho.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
      (fun h => mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
  rw [div_eq_div_iff (sub_ne_zero.mpr hy) hp.ne']
  linarith

variable (h : Front P)
include h

theorem exterior_empty (hx : x ∈ spokes P) (hy : y ∈ spokes P) (hl : x < y) :
    (upper P x).card + (upper P y).card ≤ idx (angles P) x + revIdx (angles P) y + 2 := by
  have ht : Ratios (upper P y) (upper P x) (externalRatios P x y) :=
    ⟨h.up hy,h.up hx,fun _ hz => upper_pos hz,fun _ hz => upper_pos hz,
      fun _ hz _ hw => outside_hit hl hw hz⟩
  have := ht.card
  have := outside_card P x y
  omega

theorem left_nonempty (hx : x ∈ spokes P) (ha : (radii P 1).Nonempty) :
    (radii P 1).card + (upper P x).card ≤ idx (angles P) x + 1 := by
  let E := ((angles P).filter (· < x)).image (fun z => x-z)
  have ht : Ratios (radii P 1) (upper P x) E := by
    refine ⟨ha,h.up hx,fun _ hz => radii_pos one_ne_zero hz,fun _ hz => upper_pos hz,?_⟩
    intro a ha b hb
    have hm := chord_axis (radii_mem one_ne_zero ha) (upper_mem hb) (upper_pos hb).ne'
    have hl := sub_lt_self x (div_pos (radii_pos one_ne_zero ha) (upper_pos hb))
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hm,hl⟩,sub_sub_cancel ..⟩
  exact ht.card.trans (Nat.add_le_add_right card_image_le _)

theorem right_nonempty (hx : x ∈ spokes P) (ha : (radii P 1).Nonempty) :
    (radii P 1).card + (upper P x).card ≤ revIdx (angles P) x + 1 := by
  have ht : Ratios (radii P 1) (lower P x) (rightWing (angles P) x) := by
    refine ⟨ha,h.down hx,fun _ hz => radii_pos one_ne_zero hz,fun _ hz => lower_pos hz,?_⟩
    intro a ha b hb
    have hh := lower_mem hb
    rw [smul_neg,←neg_smul] at hh
    have hm := chord_axis (radii_mem one_ne_zero ha) hh (neg_ne_zero.mpr (lower_pos hb).ne')
    rw [div_neg,sub_neg_eq_add] at hm
    have hl := lt_add_of_pos_right x (div_pos (radii_pos one_ne_zero ha) (lower_pos hb))
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hm,hl⟩,add_sub_cancel_left ..⟩
  rw [←h.balance x]
  exact ht.card.trans (Nat.add_le_add_right card_image_le _)

theorem exterior (hx : x ∈ spokes P) (hy : y ∈ spokes P) (hl : x < y) :
    2*(radii P 1).card + (upper P x).card + (upper P y).card ≤
      idx (angles P) x + revIdx (angles P) y + 2 := by
  by_cases he : (radii P 1).Nonempty
  · have := h.left_nonempty hx he
    have := h.right_nonempty hy he
    omega
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero,zero_add]
  exact h.exterior_empty hx hy hl

end Front

end Directions.Critical
