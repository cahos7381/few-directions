module

public import Directions.Occupancy.SmallProduct
public import Directions.Occupancy.MomentBound

/-!
# Dense cosets give all directions with distinct endpoints

The only new hypothesis is that the square map is at most two-to-one.
The main result, small_restricted, is a normalized inverse theorem for
restricted products. It does not assume a Kneser or restricted-sum theorem.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {H A X Y : Finset G} {u v d : G}

theorem IsFiniteSubgroup.complementary (h : IsFiniteSubgroup H)
    (hd : d ∈ translate (u * v) H) (hy : Y ⊆ translate v H) :
    translate d Y⁻¹ ⊆ translate u H := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_translate_iff.mp hd
  obtain ⟨s, hs, rfl⟩ := mem_translate_iff.mp hz
  obtain ⟨y, hy', rfl⟩ := mem_inv.mp hs
  obtain ⟨w, hw, rfl⟩ := mem_translate_iff.mp (hy hy')
  refine mem_translate_iff.mpr ⟨_, h.mul_mem ht (h.inv_mem hw), ?_⟩
  rw [mul_inv_rev]
  calc
    _ = u * (t * w⁻¹) * (v * v⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = _ := by ac_rfl

theorem dense_pair (hsq : SquareBound G) (h : IsFiniteSubgroup H)
    (hx : X ⊆ translate u H) (hy : Y ⊆ translate v H)
    (hxa : X ⊆ A) (hya : Y ⊆ A) (hsize : H.card + 2 < X.card + Y.card) :
    translate (u * v) H ⊆ restricted A := by
  intro d hd
  by_contra hn
  have hcap : (X ∩ translate d Y⁻¹).card ≤ 2 := by
    apply hsq _ d
    intro x hm
    obtain ⟨hx', hy'⟩ := mem_inter.mp hm
    obtain ⟨s, hs, rfl⟩ := mem_translate_iff.mp hy'
    obtain ⟨y, hy'', rfl⟩ := mem_inv.mp hs
    have he : d * y⁻¹ = y := by
      by_contra hne
      exact hn (mem_restricted.mpr ⟨_, hxa hx', y, hya hy'', hne,
        by rw [mul_assoc, inv_mul_cancel, mul_one]⟩)
    exact (congrArg ((d * y⁻¹) * ·) he).trans (by rw [mul_assoc, inv_mul_cancel, mul_one])
  have hle := card_le_card (union_subset hx (h.complementary hd hy))
  rw [card_translate] at hle
  have he := card_inter_add_card_union X (translate d Y⁻¹)
  rw [card_translate, card_inv] at he
  omega

theorem dense_one (hsq : SquareBound G) (h : IsFiniteSubgroup H) (hs : A ⊆ H)
    (hsize : H.card + 2 < 2 * A.card) :
    restricted A = H := by
  refine Subset.antisymm ((restricted_subset _).trans ((mul_subset_mul hs hs).trans
    h.mul_self.subset)) ?_
  have ht : A ⊆ translate 1 H := by rwa [translate_one]
  simpa only [one_mul, translate_one] using
    dense_pair hsq h ht ht (Subset.refl A) (Subset.refl A) (by omega)

theorem dense_two (hsq : SquareBound G) (h : IsFiniteSubgroup H)
    (hs : A ⊆ H ∪ translate u H) (hsize : 3 * H.card + 2 < 2 * A.card) :
    restricted A = H ∪ translate u H ∪ translate (u * u) H := by
  refine Subset.antisymm ((restricted_subset _).trans ((mul_subset_mul hs hs).trans
    (h.double_mul u).subset)) ?_
  let X := A ∩ H
  let Y := A ∩ translate u H
  have hax : X ⊆ A := inter_subset_left
  have hay : Y ⊆ A := inter_subset_left
  have hx : X ⊆ H := inter_subset_right
  have hy : Y ⊆ translate u H := inter_subset_right
  have hxt : X ⊆ translate 1 H := by rwa [translate_one]
  have hx' := card_le_card hx
  have hy' := card_le_card hy
  rw [card_translate] at hy'
  have hxy : A ⊆ X ∪ Y := by
    intro z hz
    exact (mem_union.mp (hs hz)).elim (fun hh => mem_union_left _ (mem_inter.mpr ⟨hz, hh⟩))
      (fun hh => mem_union_right _ (mem_inter.mpr ⟨hz, hh⟩))
  have he := (card_le_card hxy).trans (card_union_le X Y)
  refine union_subset (union_subset ?_ ?_) (dense_pair hsq h hy hy hay hay (by omega))
  · simpa only [one_mul, translate_one] using dense_pair hsq h hxt hxt hax hax (by omega)
  · simpa only [one_mul] using dense_pair hsq h hxt hy hax hay (by omega)

/-- The finite threshold is uniform in the ambient group. -/
def productThreshold : ℕ := 1000

/-- A normalized set with few restricted products has one or two dense cosets.
The restricted product set consists of exactly one or three full cosets. -/
theorem small_restricted (hsq : SquareBound G) (h1 : 1 ∈ A)
    (hn : productThreshold ≤ A.card) (hsmall : 50 * (restricted A).card ≤ 81 * A.card) :
    ∃ H : Finset G, IsFiniteSubgroup H ∧
      ((A ⊆ H ∧ H.card + 2 < 2 * A.card ∧ restricted A = H) ∨
      ∃ g ∈ A, g ∉ H ∧ g * g ∉ H ∧ A ⊆ H ∪ translate g H ∧
        3 * H.card + 2 < 2 * A.card ∧
        restricted A = H ∪ translate g H ∪ translate (g * g) H) := by
  unfold productThreshold at hn
  have hm := no_missing hsq hn (by omega)
  rw [hm] at hsmall
  obtain ⟨H, hh, he | ⟨g, hg, hgn, hgg, hs, ht⟩⟩ := small_product h1 (by omega)
  · exact ⟨_, hh, Or.inl ⟨he.1, he.2, dense_one hsq hh he.1 he.2⟩⟩
  · exact ⟨_, hh, Or.inr ⟨g, hg, hgn, hgg, hs, ht, dense_two hsq hh hs ht⟩⟩

end Directions
