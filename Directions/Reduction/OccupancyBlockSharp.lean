module

public import Directions.Reduction.OccupancyBlocks

/-!
# Separated partitions in the sharp range
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem direction_pairs (V : Finset ℂ) : 2*(lines V).card + V.card ≤ V.card^2 := by
  rw [card_lines]
  induction V using Finset.induction_on with
  | empty =>
    have he : codes (∅ : Finset ℂ) = ∅ := by
      ext d
      simp [mem_codes]
    rw [he]
    simp
  | @insert a V ha ih =>
    have h := card_union_le (codes V) (V.image (fan a))
    have hi : (V.image (fan a)).card ≤ V.card := card_image_le
    rw [codes_insert ha,card_insert_of_notMem ha]
    nlinarith

variable {C : ℂ → Finset ℂ}

theorem block_cover (hg : General P) (hv : General V) (hn : 3 ≤ V.card)
    (hs : ∀ x∈V, C x ⊆ P) (hc : ∀ x∈V, (C x).Nonempty)
    (hd : ∀ x∈V, ∀ y∈V, x ≠ y →
      Disjoint (convexHull ℝ (C x : Set ℂ)) (convexHull ℝ (C y : Set ℂ)))
    (ha : apart V C) (he : P ⊆ V.biUnion C) :
    2*P.card ≤ (lines P).card + (lines V).card := by
  have h := (card_le_card he).trans card_biUnion_le
  exact (Nat.mul_le_mul_left 2 h).trans (block_bound hg hv hn hs hc hd ha)

theorem block_sharp (hg : General P) (hv : General V) (hn : 3 ≤ V.card)
    (hs : ∀ x∈V, C x ⊆ P) (hc : ∀ x∈V, (C x).Nonempty)
    (hd : ∀ x∈V, ∀ y∈V, x ≠ y →
      Disjoint (convexHull ℝ (C x : Set ℂ)) (convexHull ℝ (C y : Set ℂ)))
    (ha : apart V C) (he : P ⊆ V.biUnion C)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    P.card + V.card + 4 ≤ V.card^2 := by
  have := block_cover hg hv hn hs hc hd ha he
  have := direction_pairs V
  omega

end Occupancy
end Directions
