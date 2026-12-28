module

public import Directions.Occupancy.GapFive

/-!
# Alternating paths with one extra mixed product

For even rim size, the two colours must have equal size. Either both are
supported on almost all of the group already, or the small-expansion
estimate applies to each colour with one extra product allowed.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {V X Y : Finset ℂˣ}

theorem PairData.near (h : PairData V X Y 0) (hy : Y.card ≤ X.card) :
    2*X.card ≤ (restricted X).card + 3 ∧
      (samePairs X Y).card + 2 ≤ (X ∪ Y).card ∧
      (otherPairs X Y).card ≤ (X ∪ Y).card + 1 ∧ X.card ≤ Y.card + 1 := by
  obtain ⟨z,hz,hn⟩ := not_subset.mp (h.larger_missing hy)
  have hm : z ∈ missing X := mem_sdiff.mpr ⟨hz,fun he => hn (mem_union_left _ he)⟩
  obtain ⟨u,hu,rfl⟩ := exists_square_of_missing hm
  have hw := owner_wang h.group h.neg ((subset_union_left ..).trans h.sub) (u := u)
    (mem_owners.mpr ⟨hu,(mem_sdiff.mp hm).2⟩)
  have h₁ : (restricted X).card ≤ (samePairs X Y).card := card_le_card (subset_union_left ..)
  have h₂ : (Signed.diagonal (X ∪ Y)).card ≤ (otherPairs X Y).card :=
    card_le_card (subset_union_right ..)
  have := h.size
  have := h.bound
  have := card_union_of_disjoint h.disj
  exact ⟨hw,by omega,by omega,by omega⟩

theorem PairData.balance (h : PairData V X Y 0) (he : Even (X ∪ Y).card) :
    X.card = Y.card := by
  have := card_union_of_disjoint h.disj
  rw [Nat.even_iff] at he
  rcases le_total Y.card X.card with hle|hle
  · have := (h.near hle).2.2.2
    omega
  have := (h.flip.near hle).2.2.2
  omega

theorem PairData.near_owners (h : PairData V X Y 0) (he : X.card = Y.card)
    (hx : 137 ≤ X.card) (hl : (X ∪ Y).card+3 ≤ V.card) :
    3*(owners X).card ≤ X.card+1 := by
  obtain ⟨hw,ht,hj,_⟩ := h.near he.symm.le
  have hxy : (X*Y).card ≤ (otherPairs X Y).card := card_le_card (subset_union_left ..)
  have := card_union_of_disjoint h.disj
  have hp : (restricted Y \ (X*X)).card ≤ 1 := by
    have hs : restricted Y \ (X*X) ⊆ samePairs X Y \ restricted X :=
      sdiff_subset_sdiff (subset_union_right ..) (restricted_subset _)
    have hc := card_le_card hs
    rw [card_sdiff_of_subset (show restricted X ⊆ samePairs X Y from subset_union_left ..)] at hc
    omega
  have hxs : (restricted X).card ≤ (samePairs X Y).card := card_le_card (subset_union_left ..)
  have hg := spread_one_extra h.group h.neg h.sub h.one h.generates (by omega) hp
  have hy : TwoAtom.Valid V X Y := ⟨by omega,(subset_union_right ..).trans h.sub,by omega⟩
  exact effective_owners (b := 1) (by decide) h.group h.neg ((subset_union_left ..).trans h.sub)
    hx hg (by omega) hy (by omega)

theorem PairData.dense_four (h : PairData V X Y 0) (he : X.card = Y.card)
    (hn : 274 ≤ (X ∪ Y).card) :
    Coloured V X Y 0 ∧ 4*V.card+3 < 4*(X ∪ Y).card+V.card := by
  by_cases hl : (X ∪ Y).card+3 ≤ V.card
  · have := card_union_of_disjoint h.disj
    have hx := h.near_owners he (by omega) hl
    have hy := h.flip.near_owners he.symm (by omega) (by rwa [union_comm])
    have hs : blanks X Y ⊆ Signed.diagonal (owners X ∪ owners Y) := by
      intro t ht
      obtain ⟨hd,hn'⟩ := mem_sdiff.mp ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
      refine mem_image.mpr ⟨u,?_,rfl⟩
      rcases mem_union.mp hu with hu|hu
      · exact mem_union_left _ (mem_owners.mpr ⟨hu,fun e => hn' (mem_union_left _ e)⟩)
      exact mem_union_right _ (mem_owners.mpr ⟨hu,fun e => hn' (mem_union_right _ e)⟩)
    have := ((card_le_card hs).trans card_image_le).trans (card_union_le ..)
    have := h.count
    have hd := h.full (by omega)
    have := hd.count
    exact ⟨hd,by omega⟩
  have := card_le_card (TwoAtom.prod_sub h.group h.sub h.sub)
  exact ⟨h.full (by omega), by omega⟩

end Phase

end Directions
