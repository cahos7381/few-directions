module

public import Directions.Occupancy.OwnerFibres
public import Directions.Occupancy.Alternating

/-!
# Effective exclusion of the two-colour case

When the underlying product set is not known to fill the group, count
it first. A deficit on just one side forces small doubling. Otherwise
both colours have exactly the same restricted product set. The estimates
on missing squares then supply the required density without any use of
the removal lemma.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {V X Y : Finset ℂˣ}

variable {k : ℕ}

structure PairData (V X Y : Finset ℂˣ) (k : ℕ := 1) : Prop where
  group : IsFiniteSubgroup V
  neg : (-1 : ℂˣ) ∉ V
  disj : Disjoint X Y
  sub : X ∪ Y ⊆ V
  one : 1 ∈ X ∪ Y
  generates : TwoAtom.Generates V (X ∪ Y)
  bound : (samePairs X Y).card + (otherPairs X Y).card + 2 + k ≤ 2*(X ∪ Y).card

theorem PairData.flip (h : PairData V X Y k) : PairData V Y X k := by
  refine ⟨h.group,h.neg,h.disj.symm,by rw [union_comm]; exact h.sub,
    by rw [union_comm]; exact h.one,by rw [union_comm]; exact h.generates,?_⟩
  rw [samePairs,otherPairs,union_comm (restricted Y),union_comm Y X,mul_comm Y X]
  exact h.bound

theorem PairData.size (h : PairData V X Y k) :
    (Signed.diagonal (X ∪ Y)).card = (X ∪ Y).card :=
  ((odd_free h.group h.neg).mono h.sub).diagonal_card sign

theorem PairData.count (h : PairData V X Y k) :
    ((X ∪ Y)*(X ∪ Y)).card + 2 + k ≤ (X ∪ Y).card + (blanks X Y).card := by
  have hl := card_le_card (cover_pairs X Y)
  have hi : Signed.diagonal (X ∪ Y) ∩ samePairs X Y ⊆ samePairs X Y ∩ otherPairs X Y :=
    subset_inter inter_subset_right (inter_subset_left.trans (subset_union_right ..))
  have := card_le_card hi
  have := h.size
  have := h.bound
  have := card_union_add_card_inter (samePairs X Y) (otherPairs X Y)
  have := card_sdiff_add_card_inter (Signed.diagonal (X ∪ Y)) (samePairs X Y)
  unfold blanks
  omega

theorem PairData.full (h : PairData V X Y k)
    (hl : 2*((X ∪ Y)*(X ∪ Y)).card < 3*(X ∪ Y).card) : Coloured V X Y k := by
  have hh := Signed.subgroup_of_small h.one hl
  have ht := TwoAtom.prod_sub h.group h.sub h.sub
  have hv := h.generates _ ht hh (subset_mul_left _ h.one)
  exact ⟨h.group,h.neg,h.disj,h.sub,hv.trans (cover_pairs ..),h.bound⟩

theorem PairData.larger_missing (h : PairData V X Y k) (hy : Y.card ≤ X.card) :
    ¬X*X ⊆ samePairs X Y := by
  intro he
  have hb : blanks X Y ⊆ Signed.diagonal Y := by
    intro z hz
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    have hu' := (mem_union.mp hu).resolve_left (fun hx => hn (he (mul_mem_mul hx hx)))
    exact mem_image_of_mem _ hu'
  have hc := (card_le_card hb).trans card_image_le
  have := card_union_of_disjoint h.disj
  have := h.count
  exact (h.full (by omega)).larger_missing hy he

theorem PairData.critical (h : PairData V X Y) (hy : Y.card ≤ X.card) :
    X.card = Y.card ∧ (restricted X).card + 3 = 2*X.card ∧
      restricted X = samePairs X Y ∧ (X*Y).card ≤ X.card + Y.card := by
  obtain ⟨z,hz,hn⟩ := not_subset.mp (h.larger_missing hy)
  have hm : z ∈ missing X := mem_sdiff.mpr ⟨hz,fun he => hn (mem_union_left _ he)⟩
  obtain ⟨u,hu,rfl⟩ := exists_square_of_missing hm
  have hs : X ⊆ V := (subset_union_left ..).trans h.sub
  have hw := owner_wang h.group h.neg hs (u := u)
    (mem_owners.mpr ⟨hu,(mem_sdiff.mp hm).2⟩)
  have hs' : restricted X ⊆ samePairs X Y := subset_union_left ..
  have hl := card_le_card hs'
  have ht : (Signed.diagonal (X ∪ Y)).card ≤ (otherPairs X Y).card :=
    card_le_card (subset_union_right ..)
  have ht' : (X*Y).card ≤ (otherPairs X Y).card := card_le_card (subset_union_left ..)
  have := h.size
  have := card_union_of_disjoint h.disj
  have := h.bound
  exact ⟨by omega,by omega,eq_of_subset_of_card_le hs' (by omega),by omega⟩

theorem PairData.owner_bound (h : PairData V X Y) (he : X.card = Y.card)
    (hx : 73 ≤ X.card) (hlarge : (X ∪ Y).card+2 ≤ V.card) :
    3*(owners X).card ≤ X.card+1 := by
  obtain ⟨_,ht,hs,hm⟩ := h.critical he.symm.le
  have hp : restricted Y ⊆ X*X :=
    (show restricted Y ⊆ samePairs X Y from subset_union_right ..).trans
      (hs.symm.subset.trans (restricted_subset _))
  have hg := spread_of_pairs h.group h.neg h.sub h.one h.generates (by omega) hp
  have := card_union_of_disjoint h.disj
  have hvalid : TwoAtom.Valid V X Y :=
    ⟨by omega,(subset_union_right ..).trans h.sub,by omega⟩
  exact effective_owners (b := 0) (by decide) h.group h.neg ((subset_union_left ..).trans h.sub)
    hx hg (by omega) hvalid hm

theorem PairData.few (h : PairData V X Y) (hy : Y.card ≤ X.card)
    (hn : 146 ≤ (X ∪ Y).card) (hlarge : (X ∪ Y).card+2 ≤ V.card) :
    3*(blanks X Y).card ≤ (X ∪ Y).card+2 := by
  have he := (h.critical hy).1
  have hc := card_union_of_disjoint h.disj
  have hx := h.owner_bound he (by omega) hlarge
  have hy' := h.flip.owner_bound he.symm (by omega) (by rwa [union_comm])
  have hs : blanks X Y ⊆ Signed.diagonal (owners X ∪ owners Y) := by
    intro t ht
    obtain ⟨hd,hn'⟩ := mem_sdiff.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    refine mem_image.mpr ⟨u,?_,rfl⟩
    rcases mem_union.mp hu with hu|hu
    · exact mem_union_left _ (mem_owners.mpr ⟨hu,fun e => hn' (mem_union_left _ e)⟩)
    exact mem_union_right _ (mem_owners.mpr ⟨hu,fun e => hn' (mem_union_right _ e)⟩)
  have := ((card_le_card hs).trans card_image_le).trans (card_union_le ..)
  omega

theorem PairData.large_contra (h : PairData V X Y) (hn : 146 ≤ (X ∪ Y).card)
    (hy : Y.card ≤ X.card) : False := by
  by_cases he : (X ∪ Y).card+2 ≤ V.card
  · have hf := h.few hy hn he
    have := h.count
    have ht := h.full (by omega)
    have := ht.count
    exact ht.impossible hy (by omega)
  have := card_le_card (TwoAtom.prod_sub h.group h.sub h.sub)
  exact (h.full (by omega)).impossible hy (by omega)

theorem PairData.impossible (h : PairData V X Y) (hn : 146 ≤ (X ∪ Y).card) : False := by
  rcases le_total Y.card X.card with hl|hl
  · exact h.large_contra hn hl
  exact h.flip.large_contra (by rwa [union_comm]) hl

end Phase

end Directions
