module

public import Directions.NearMinimum.ActualFold

/-!
# An odd rim with two missing directions

The larger colour has one more point. Its restricted pairs already
exhaust the same-colour budget, so every mixed product is a square
of an occupied point. Both colours give small witnesses, even though
their restricted products may differ by up to two elements.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {V X Y A : Finset ℂˣ}

theorem PairData.unbalanced (h : PairData V X Y 0) (ho : Odd (X ∪ Y).card)
    (hy : Y.card ≤ X.card) :
    X.card = Y.card+1 ∧ (samePairs X Y).card+2 = (X ∪ Y).card ∧
      otherPairs X Y = Signed.diagonal (X ∪ Y) := by
  have ha := card_union_of_disjoint h.disj
  have hs : restricted X ⊆ samePairs X Y := subset_union_left ..
  have ht : Signed.diagonal (X ∪ Y) ⊆ otherPairs X Y := subset_union_right ..
  obtain ⟨hw,hT,_,hx⟩ := h.near hy
  have := card_le_card hs
  have := card_le_card ht
  have := h.bound
  have := h.size
  rw [Nat.odd_iff] at ho
  exact ⟨by omega,by omega,(eq_of_subset_of_card_le ht (by omega)).symm⟩

theorem PairData.unequal_owners (h : PairData V X Y 0)
    (hx : 73 ≤ X.card) (hy : 73 ≤ Y.card)
    (hy' : Y.card ≤ X.card+1) (ht : (samePairs X Y).card+2 = (X ∪ Y).card)
    (hm : (otherPairs X Y).card = (X ∪ Y).card)
    (hl : (X ∪ Y).card+2 ≤ V.card) :
    3*(owners X).card ≤ X.card+1 := by
  rcases (owners X).eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  have hs : X ⊆ V := (subset_union_left ..).trans h.sub
  have hw := owner_wang h.group h.neg hs hu
  have hxy : (X*Y).card ≤ (otherPairs X Y).card := card_le_card (subset_union_left ..)
  have := card_union_of_disjoint h.disj
  have hp : (restricted Y \ (X*X)).card ≤ 2 := by
    have he : restricted Y \ (X*X) ⊆ samePairs X Y \ restricted X :=
      sdiff_subset_sdiff (subset_union_right ..) (restricted_subset _)
    have hc := card_le_card he
    rw [card_sdiff_of_subset (show restricted X ⊆ samePairs X Y from subset_union_left ..)] at hc
    omega
  have hr : (restricted X).card ≤ (samePairs X Y).card := card_le_card (subset_union_left ..)
  have hg := spread_two_extra h.group h.neg h.sub h.one h.generates (by omega) hp
  have hv : TwoAtom.Valid V X Y := ⟨by omega,(subset_union_right ..).trans h.sub,by omega⟩
  exact effective_owners (b := 0) (by decide) h.group h.neg hs hx hg (by omega) hv (by omega)

theorem PairData.unbalanced_full (h : PairData V X Y 0)
    (ho : Odd (X ∪ Y).card) (hn : 147 ≤ (X ∪ Y).card) (hy : Y.card ≤ X.card) :
    X ∪ Y = V := by
  obtain ⟨he,ht,hm⟩ := h.unbalanced ho hy
  have hJ : (otherPairs X Y).card = (X ∪ Y).card := by rw [hm,h.size]
  have hs := h.sub
  refine eq_of_subset_of_card_le hs ?_
  by_contra! hl
  have hodd := odd_subgroup h.group h.neg
  rw [Nat.odd_iff] at ho hodd
  have hv : (X ∪ Y).card+2 ≤ V.card := by omega
  have := card_union_of_disjoint h.disj
  have hx := h.unequal_owners (by omega) (by omega) (by omega) ht hJ hv
  have hy' := h.flip.unequal_owners (by omega) (by omega) (by omega)
    (by rwa [samePairs,union_comm,union_comm Y X])
    (by rw [otherPairs,mul_comm Y X,union_comm Y X]; exact hJ) (by rwa [union_comm])
  have hb : blanks X Y ⊆ Signed.diagonal (owners X ∪ owners Y) := by
    intro t ht
    obtain ⟨hd,hn'⟩ := mem_sdiff.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    refine mem_image.mpr ⟨u,?_,rfl⟩
    rcases mem_union.mp hu with hu|hu
    · exact mem_union_left _ (mem_owners.mpr ⟨hu,fun e => hn' (mem_union_left _ e)⟩)
    exact mem_union_right _ (mem_owners.mpr ⟨hu,fun e => hn' (mem_union_right _ e)⟩)
  have := ((card_le_card hb).trans card_image_le).trans (card_union_le ..)
  have := h.count
  have hc := h.full (by omega)
  have := hc.count
  have hp := hc.extra (by omega) hl
  exact sdiff_nonempty.mp hp ((show X*Y ⊆ otherPairs X Y from subset_union_left ..).trans hm.subset)

theorem PairData.odd_full (h : PairData V X Y 0) (ho : Odd (X ∪ Y).card)
    (hn : 147 ≤ (X ∪ Y).card) :
    X ∪ Y = V ∧ (samePairs X Y).card+2 = (X ∪ Y).card := by
  rcases le_total Y.card X.card with hy|hy
  · exact ⟨h.unbalanced_full ho hn hy,(h.unbalanced ho hy).2.1⟩
  have ho' : Odd (Y ∪ X).card := by rwa [union_comm]
  have he := (h.flip.unbalanced ho' hy).2.1
  rw [samePairs,union_comm (restricted Y),union_comm Y X] at he
  exact ⟨by rw [union_comm]; exact h.flip.unbalanced_full ho' (by rwa [union_comm]) hy,he⟩

theorem actual_even (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hu : UnitSet (coords A)) (hn : 147 ≤ A.card)
    (hm : width A + 2 = 2*A.card) (ho : Odd A.card) :
    ∃ V X Y : Finset ℂˣ, PairData V X Y 0 ∧ Folded V A X Y ∧ X ∪ Y = V ∧
      (samePairs X Y).card+2 = V.card := by
  have miss : (missing A).Nonempty := by
    rw [missing,sdiff_nonempty]
    intro hf
    have ho' := odd_full h1 ha hu (by omega) (Subset.antisymm hf (restricted_subset A))
    rw [Nat.odd_iff] at ho'
    omega
  have ht : (total A).card+2 ≤ 2*A.card := by rw [total_card hu]; omega
  obtain ⟨V,X,Y,hp,hs,hc⟩ := finite_at_four ha h1 hu ht miss
  have hv := (hp.odd_full (by rwa [hs]) (by omega)).1
  rw [hv] at hs
  obtain ⟨W,S,T,hh,hf⟩ := recover_fold ha h1 ht miss (by omega)
  obtain ⟨hf',hT⟩ := hh.odd_full (by rwa [hf.size]) (by rwa [hf.size])
  rw [hf'] at hT
  exact ⟨W,S,T,hh,hf,hf',hT⟩

end Phase

end Directions
