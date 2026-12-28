module

public import Directions.Occupancy.Centre

/-!
# Quarter turns in small phase sets

If S is antipode-free and SS contains every negative square, the bound
|SS| < 2|S| forces a pair separated by a quarter turn. As soon as there
are at least three phases, there have to be two such pairs.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {S : Finset ℂ} {x y c : ℂ}

def Covered (S : Finset ℂ) : Prop := ∀ x ∈ S, -(x^2) ∈ S * S

theorem ne_zero (ha : AntipodeFree S) (hx : x ∈ S) : x ≠ 0 := by
  intro he
  exact ha x hx (by rwa [he, neg_zero, ← he])

theorem first (ha : AntipodeFree S) (hc : Covered S)
    (hs : (S * S).card < 2 * S.card) : ∃ u ∈ S, I*u ∈ S := by
  let D := S.image (· ^ 2)
  have hd : D.card = S.card := ha.squares_card (Subset.refl _)
  have hi : ¬Disjoint D (D.image (-·)) := by
    intro h
    have hle : D ∪ D.image (-·) ⊆ S * S := by
      refine union_subset (image_subset_iff.mpr fun t ht => ?_) ?_
      · rw [pow_two]
        exact mul_mem_mul ht ht
      refine image_subset_iff.mpr ?_
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact hc _ hx
    have := card_le_card hle
    rw [card_union_of_disjoint h, card_image_of_injective _ neg_injective, hd] at this
    omega
  obtain ⟨d, h₁, h₂⟩ := not_disjoint_iff.mp hi
  obtain ⟨v, hv, rfl⟩ := mem_image.mp h₁
  obtain ⟨e, he, he'⟩ := mem_image.mp h₂
  obtain ⟨u, hu, rfl⟩ := mem_image.mp he
  have hh : v ^ 2 = (I*u)^2 := by rw [mul_pow, I_sq, neg_one_mul, he']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
  · exact ⟨u, hu, h ▸ hv⟩
  · exact ⟨v, hv, by rwa [h, mul_neg, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]⟩

def scale (c : ℂ) (S : Finset ℂ) := S.image (c * ·)

theorem scale_card (h : c ≠ 0) (S : Finset ℂ) : (scale c S).card = S.card :=
  card_image_of_injective _ (mul_right_injective₀ h)

theorem scale_mul (S : Finset ℂ) (c : ℂ) : scale c S * scale c S = scale (c^2) (S*S) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_, mul_mem_mul hx hy, by rw [pow_two, mul_mul_mul_comm]⟩
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hw
    rw [pow_two, mul_mul_mul_comm]
    exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem scale_free (ha : AntipodeFree S) (h : c ≠ 0) : AntipodeFree (scale c S) := by
  intro z hz hn
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  obtain ⟨v, hv, he⟩ := mem_image.mp hn
  rw [← mul_neg] at he
  exact ha _ hu (mul_left_cancel₀ h he ▸ hv)

theorem scale_covered (hc : Covered S) (c : ℂ) : Covered (scale c S) := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  rw [scale_mul, mul_pow, ← mul_neg]
  exact mem_image_of_mem _ (hc _ hu)

theorem unique_rot (ha : AntipodeFree S)
    (h : ∀ y ∈ S, I*y ∈ S → y = 1) (hx : x ∈ S) (hn : -x ∈ S ∪ scale I S) : x = 1 := by
  obtain ⟨t, ht, he⟩ := mem_image.mp ((mem_union.mp hn).resolve_left (ha x hx))
  apply h x hx
  rwa [show I*x = t by
    calc I*x = I*(-(I*t)) := by rw [he, neg_neg]
         _ = t := by rw [mul_neg, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]]

theorem mirror (ha : AntipodeFree S)
    (h : ∀ y ∈ S, I*y ∈ S → y = 1) (hx : x ∈ S ∪ scale I S)
    (hn : -x ∈ S ∪ scale I S) : x = 1 ∨ x = -1 := by
  rcases mem_union.mp hx with h₁ | h₁
  · exact Or.inl (unique_rot ha h h₁ hn)
  rcases mem_union.mp hn with h₂ | h₂
  · exact Or.inr (neg_eq_iff_eq_neg.mp (unique_rot ha h h₂ (by rwa [neg_neg])))
  exact (scale_free ha I_ne_zero x h₁ h₂).elim

theorem second (ha : AntipodeFree S) (hc : Covered S) (h1 : 1 ∈ S) (hi : I ∈ S)
    (hl : 3 ≤ S.card) (hs : (S*S).card < 2*S.card) :
    ∃ x ∈ S, I*x ∈ S ∧ x ≠ 1 := by
  by_contra! hn
  have hle : (S ∩ scale I S).card ≤ 1 := by
    apply card_le_one.mpr
    have h (y : ℂ) (hy : y ∈ S ∩ scale I S) : y = I := by
      obtain ⟨h₁, h₂⟩ := mem_inter.mp hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp h₂
      rw [hn _ ht h₁, mul_one]
    exact fun x hx y hy => (h x hx).trans (h y hy).symm
  have hsub : S ∪ scale I S ⊆ S * S := by
    refine union_subset (subset_mul_right S h1) (image_subset_iff.mpr ?_)
    exact fun _ hx => mul_mem_mul hi hx
  have hh := card_inter_add_card_union S (scale I S)
  rw [scale_card I_ne_zero] at hh
  have he := eq_of_subset_of_card_le hsub (by omega)
  have hsmall : ¬ S ⊆ {1,I} := fun h => by have := (card_le_card h).trans card_le_two; omega
  obtain ⟨x, hx, hbad⟩ := not_subset.mp hsmall
  have hm := mirror (x := x^2) ha hn (by rw [he, pow_two]; exact mul_mem_mul hx hx)
    (by rw [he]; exact hc _ hx)
  rcases hm with h | h
  · rcases sq_eq_one_iff.mp h with hh | hh
    · exact hbad (by simp [hh])
    · exact ha _ h1 (hh ▸ hx)
  rw [← I_sq] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh | hh
  · exact hbad (by simp [hh])
  · exact ha _ hi (hh ▸ hx)

end Phase

end Directions
