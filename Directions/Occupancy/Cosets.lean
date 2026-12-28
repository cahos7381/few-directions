module

public import Directions.Occupancy.Restricted

/-!
# Elementary finite coset calculus

The carrier is a finset so that products, intersections and cardinalities can
all use the same pointwise finset operations.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

variable {G : Type*} [CommGroup G] [DecidableEq G] {A B H : Finset G} {x y z : G}

def translate (x : G) (A : Finset G) := A.image (x * ·)

theorem mem_translate_iff : y ∈ translate x A ↔ ∃ a ∈ A, x * a = y := mem_image

theorem mem_translate (ha : y ∈ A) : x * y ∈ translate x A := mem_image_of_mem _ ha

theorem self_mem_translate (ha : 1 ∈ A) : x ∈ translate x A :=
  mem_translate_iff.mpr ⟨1, ha, mul_one _⟩

theorem translate_subset_mul (hx : x ∈ A) : translate x B ⊆ A * B := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_translate_iff.mp hz
  exact mul_mem_mul hx hy

theorem translate_mono (x : G) (h : A ⊆ B) : translate x A ⊆ translate x B :=
  image_mono _ h

@[simp] theorem card_translate (x : G) (A : Finset G) : (translate x A).card = A.card :=
  card_image_of_injective _ (mul_right_injective x)

@[simp] theorem translate_one (A : Finset G) : translate 1 A = A := by
  simp [translate]

theorem translate_trans (x y : G) (A : Finset G) :
    translate x (translate y A) = translate (x * y) A := by
  simp only [translate, image_image, Function.comp_def, mul_assoc]

theorem mem_translate_self {x : G} : x * y ∈ translate x A ↔ y ∈ A := by
  simp [mem_translate_iff]

theorem mem_translate_inv : y ∈ translate x A ↔ x⁻¹ * y ∈ A := by
  rw [← mem_translate_self (x := x) (y := x⁻¹ * y), mul_inv_cancel_left]

theorem translate_mul (x : G) (A B : Finset G) : translate x (A * B) = translate x A * B := by
  ext z
  rw [mem_translate_iff, mem_mul]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp ht
    exact ⟨_, mem_translate ha, b, hb, mul_assoc ..⟩
  · rintro ⟨y, hy, b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_translate_iff.mp hy
    exact ⟨_, mul_mem_mul ha hb, (mul_assoc ..).symm⟩

theorem mul_translate (x : G) (A B : Finset G) : A * translate x B = translate x (A * B) := by
  rw [mul_comm, ← translate_mul, mul_comm B]

theorem translate_union (x : G) (A B : Finset G) :
    translate x (A ∪ B) = translate x A ∪ translate x B := image_union ..

structure IsFiniteSubgroup (H : Finset G) : Prop where
  one_mem : 1 ∈ H
  mul_mem : ∀ {x y}, x ∈ H → y ∈ H → x * y ∈ H
  inv_mem : ∀ {x}, x ∈ H → x⁻¹ ∈ H

namespace IsFiniteSubgroup

omit [DecidableEq G] in
theorem nonempty (h : IsFiniteSubgroup H) : H.Nonempty := ⟨1, h.one_mem⟩

omit [DecidableEq G] in
theorem div_mem (h : IsFiniteSubgroup H) (hx : x ∈ H) (hy : y ∈ H) : x / y ∈ H := by
  rw [div_eq_mul_inv]
  exact h.mul_mem hx (h.inv_mem hy)

def subgroup (h : IsFiniteSubgroup H) : Subgroup G where
  carrier := ↑H
  mul_mem' := h.mul_mem
  one_mem' := h.one_mem
  inv_mem' := h.inv_mem

theorem mul_self (h : IsFiniteSubgroup H) : H * H = H := by
  refine Subset.antisymm ?_ (subset_mul_right _ h.one_mem)
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
  exact h.mul_mem hx hy

theorem translate_eq (h : IsFiniteSubgroup H) (hx : x ∈ H) : translate x H = H := by
  apply eq_of_subset_of_card_le _ (card_translate _ _).ge
  exact (translate_subset_mul hx).trans h.mul_self.subset

theorem coset_eq (h : IsFiniteSubgroup H) (hx : x ∈ translate y H) :
    translate x H = translate y H := by
  obtain ⟨z, hz, rfl⟩ := mem_translate_iff.mp hx
  rw [← translate_trans, h.translate_eq hz]

theorem disjoint_of_ne (h : IsFiniteSubgroup H) (he : translate x H ≠ translate y H) :
    Disjoint (translate x H) (translate y H) :=
  disjoint_left.mpr fun _ hx hy => he ((h.coset_eq hx).symm.trans (h.coset_eq hy))

theorem disjoint_of_notMem (h : IsFiniteSubgroup H) (hx : x ∉ H) : Disjoint H (translate x H) := by
  refine disjoint_left.mpr fun y hy ht => hx ?_
  exact (h.coset_eq ht ▸ self_mem_translate h.one_mem : x ∈ translate y H) |>
    fun hm => (h.translate_eq hy) ▸ hm

theorem mul_coset (h : IsFiniteSubgroup H) (x y : G) :
    translate x H * translate y H = translate (x * y) H := by
  rw [← translate_mul, mul_translate, h.mul_self, translate_trans]

theorem card_two_cosets (h : IsFiniteSubgroup H) (hx : x ∉ H) :
    (H ∪ translate x H).card = 2 * H.card := by
  rw [card_union_of_disjoint (h.disjoint_of_notMem hx), card_translate, two_mul]

theorem translates_subset (h : IsFiniteSubgroup H) (hs : A ⊆ H) : A * H ⊆ H := by
  exact (mul_subset_mul hs (Subset.refl _)).trans h.mul_self.subset

end IsFiniteSubgroup

end Directions
