module

public import Directions.Occupancy.Cosets

/-!
# A unique product and missing squares

The unique-representation case of the Scherk–Kemperman bound uses
a size-preserving Dyson transform. For a missing square we discard the possible
second square root from one factor only.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A B S : Finset G} {x y d : G}

/-- Every value has at most two square roots. -/
def SquareBound (G : Type*) [CommGroup G] : Prop :=
  ∀ (S : Finset G) (d : G), (∀ x ∈ S, x * x = d) → S.card ≤ 2

namespace Energy

def UniqueOne (A B : Finset G) : Prop :=
  1 ∈ A ∧ 1 ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, x * y = 1 → x = 1

theorem transform_step (hu : UniqueOne A B) (hn : 1 < B.card) :
    ∃ t ∈ A, ¬ translate t B ⊆ A := by
  by_contra! h
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ B, b ≠ 1 := by
    by_contra! he
    exact hn.not_ge (card_le_one.mpr fun x hx y hy => (he x hx).trans (he y hy).symm)
  have he : translate b A ⊆ A := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_translate_iff.mp hz
    rw [mul_comm]
    exact h t ht (mem_translate hb)
  have heq := eq_of_subset_of_card_le he (card_translate b A).ge
  obtain ⟨u, ht, he'⟩ := mem_translate_iff.mp (show 1 ∈ translate b A by rw [heq]; exact hu.1)
  have hu' := hu.2.2 u ht b hb (by rwa [mul_comm])
  exact hb1 (by rwa [hu', mul_one] at he')

theorem scherk {A B : Finset G} (hu : UniqueOne A B) : A.card + B.card ≤ (A * B).card + 1 := by
  by_cases hn : 1 < B.card
  · obtain ⟨t, ht, hbad⟩ := transform_step hu hn
    let X := A ∪ translate t B
    let Y := B ∩ translate t⁻¹ A
    have hy : translate t Y = A ∩ translate t B := by
      ext x
      rw [mem_translate_inv, mem_inter, mem_translate_inv (x := t⁻¹), inv_inv, mul_inv_cancel_left,
        mem_inter, mem_translate_inv, and_comm]
    have hsmall : Y.card < B.card := by
      rw [← card_translate t Y, hy, ← card_translate t B]
      exact card_lt_card ⟨inter_subset_right, fun he => hbad (he.trans inter_subset_left)⟩
    have hcard : X.card + Y.card = A.card + B.card := by
      rw [← card_translate t Y, hy, show X = _ from rfl, card_union_add_card_inter, card_translate]
    have hY : ∀ y ∈ Y, t * y ∈ A := by
      intro y hm
      have he := (mem_inter.mp hm).2
      rwa [mem_translate_inv, inv_inv] at he
    have hs : X * Y ⊆ A * B := by
      intro z hz
      obtain ⟨x, hx, y, hmy, rfl⟩ := mem_mul.mp hz
      rcases mem_union.mp hx with hx | hx
      · exact mul_mem_mul hx (mem_inter.mp hmy).1
      obtain ⟨b, hb, rfl⟩ := mem_translate_iff.mp hx
      rw [mul_right_comm]
      exact mul_mem_mul (hY _ hmy) hb
    have hu' : UniqueOne X Y := by
      refine ⟨mem_union_left _ hu.1, mem_inter.mpr ⟨hu.2.1, ?_⟩, ?_⟩
      · rwa [mem_translate_inv, inv_inv, mul_one]
      intro x hx y hm he
      have hyB := (mem_inter.mp hm).1
      rcases mem_union.mp hx with hx | hx
      · exact hu.2.2 x hx y hyB he
      obtain ⟨b, hb, rfl⟩ := mem_translate_iff.mp hx
      have hty := hu.2.2 _ (hY _ hm) _ hb (by rwa [mul_right_comm])
      have ht1 := hu.2.2 _ ht _ hyB hty
      have hy1 : y = 1 := by rwa [ht1, one_mul] at hty
      rwa [hy1, mul_one] at he
    exact hcard ▸ (scherk hu').trans (Nat.add_le_add_right (card_le_card hs) 1)
  · have := card_le_card (subset_mul_left A hu.2.1)
    omega
termination_by B.card

theorem normalize (hm : (missing A).Nonempty) :
    ∃ B : Finset G, B.card = A.card ∧ (restricted B).card = (restricted A).card ∧
      1 ∈ B ∧ 1 ∈ missing B := by
  obtain ⟨d, hd⟩ := hm
  obtain ⟨u, hu, rfl⟩ := exists_square_of_missing hd
  let B := translate u⁻¹ A
  have hx : 1 ∈ B := mem_translate_iff.mpr ⟨u, hu, inv_mul_cancel _⟩
  have he : restricted B = translate (u⁻¹ * u⁻¹) (restricted A) := by
    ext d
    constructor
    · intro h
      obtain ⟨x, hx, y, hy, hn, rfl⟩ := mem_restricted.mp h
      obtain ⟨a, ha, rfl⟩ := mem_translate_iff.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_translate_iff.mp hy
      rw [mul_mul_mul_comm]
      exact mem_translate (mul_mem_restricted ha hb (ne_of_apply_ne (u⁻¹ * ·) hn))
    · intro h
      obtain ⟨z, hz, rfl⟩ := mem_translate_iff.mp h
      obtain ⟨x, ha, y, hb, hn, rfl⟩ := mem_restricted.mp hz
      rw [mul_mul_mul_comm]
      exact mul_mem_restricted (mem_translate ha) (mem_translate hb)
        ((mul_right_injective _).ne hn)
  refine ⟨B, card_translate .., by rw [he, card_translate], hx,
    mem_sdiff.mpr ⟨by simpa using mul_mem_mul hx hx, ?_⟩⟩
  rw [he, mem_translate_inv, mul_inv_rev, inv_inv, mul_one]
  exact (mem_sdiff.mp hd).2

theorem full_lower (hsq : SquareBound G) (h1 : 1 ∈ A) (hm : 1 ∈ missing A) :
    2 * A.card ≤ (A * A).card + 2 := by
  let S := A.filter (fun x => x * x = 1)
  have hs := hsq S 1 (fun _ hx => (mem_filter.mp hx).2)
  have h1s : 1 ∈ S := mem_filter.mpr ⟨h1, one_mul _⟩
  let B := A \ S.erase 1
  have he : UniqueOne A B := by
    refine ⟨h1, mem_sdiff.mpr ⟨h1, by simp⟩, fun x hx y hy he => ?_⟩
    have hxy := eq_of_missing hx (mem_sdiff.mp hy).1 (he ▸ hm)
    subst y
    by_contra hn
    exact (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨hn, mem_filter.mpr ⟨hx, he⟩⟩)
  have hb := scherk he
  have hc := card_sdiff_add_card_eq_card
    (show S.erase 1 ⊆ A from (erase_subset ..).trans (filter_subset ..))
  rw [card_erase_of_mem h1s] at hc
  have hd := card_le_card (mul_subset_mul (Subset.refl A) (show B ⊆ A from sdiff_subset))
  unfold B at *
  omega

end Energy
end Directions
