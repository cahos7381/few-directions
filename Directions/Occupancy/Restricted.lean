module

public import Directions.Occupancy.Basic
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Restricted products and values missed by the off-diagonal

We work in an arbitrary commutative group, including groups with 2-torsion.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

variable {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G} {x y d : G}

/-- Products of distinct elements. -/
def restricted (A : Finset G) : Finset G := A.offDiag.image fun p => p.1 * p.2

/-- Products that are possible, but only along the diagonal. -/
def missing (A : Finset G) : Finset G := (A * A) \ restricted A

theorem mem_restricted :
    d ∈ restricted A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x * y = d := by
  simp only [restricted, mem_image, mem_offDiag, Prod.exists, and_assoc]
  grind

theorem mul_mem_restricted (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    x * y ∈ restricted A := mem_restricted.mpr ⟨x, hx, y, hy, hne, rfl⟩

theorem restricted_subset (A : Finset G) : restricted A ⊆ A * A := by
  intro d hd
  obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_restricted.mp hd
  exact mul_mem_mul hx hy

theorem missing_card (A : Finset G) :
    (missing A).card + (restricted A).card = (A * A).card := by
  rw [missing, card_sdiff_of_subset (restricted_subset _), Nat.sub_add_cancel
    (card_le_card (restricted_subset _))]

theorem eq_of_missing (hx : x ∈ A) (hy : y ∈ A) (h : x * y ∈ missing A) : x = y := by
  by_contra hn
  exact (mem_sdiff.mp h).2 (mul_mem_restricted hx hy hn)

theorem exists_square_of_missing (hd : d ∈ missing A) : ∃ x ∈ A, x * x = d := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp (mem_sdiff.mp hd).1
  obtain rfl := eq_of_missing hx hy hd
  exact ⟨_, hx, rfl⟩

theorem card_missing_le (A : Finset G) : (missing A).card ≤ A.card := by
  have hs : missing A ⊆ A.image (fun x => x * x) :=
    fun _ hd => mem_image.mpr (exists_square_of_missing hd)
  exact (card_le_card hs).trans card_image_le

theorem restricted_card_le (A : Finset G) : (restricted A).card ≤ (A * A).card :=
  card_le_card (restricted_subset _)

theorem full_card_le (A : Finset G) :
    (A * A).card ≤ (restricted A).card + A.card := by
  have := missing_card A
  have := card_missing_le A
  omega

theorem div_card_bound (h : (A * A).card ≤ 3 * A.card) : (A / A).card ≤ 9 * A.card := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ha)
  calc
    _ ≤ (A * A).card * (A * A).card := ruzsa_triangle_inequality_div_mul_mul A A A
    _ ≤ (3 * A.card) * (3 * A.card) := Nat.mul_le_mul h h
    _ = _ := by ring

end Directions
