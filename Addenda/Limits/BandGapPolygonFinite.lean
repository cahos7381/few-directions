module

public import Addenda.Limits.BandGapPolygonChoices

/-!
# Finiteness of the actual extension sets and the count excluding old vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


theorem polygon_choices_finite (hp : 5 ≤ P.card) (r n : ℕ) :
    (addedOrderSet P r n).Finite := by
  rcases (addedOrderSet P r n).eq_empty_or_nonempty with he|⟨B,hB⟩
  · rw [he]
    exact Set.finite_empty
  have hf : ExactOrder (P ∪ B) n := hB.2
  obtain ⟨A,⟨ha,hA⟩,_⟩ :=
    (whole_extension_iff (hp.trans (card_le_card subset_union_left)) hf.1).mpr hf.fits
  have hs : P ⊆ A := subset_union_left.trans hA
  apply ((A \ P).powersetCard r).finite_toSet.subset
  intro T hT
  have ht : ExactOrder (P ∪ T) n := hT.2
  have hu : P ∪ T ⊆ A := (whole_extension_test hp ha hs subset_union_left).mp ht.fits
  exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_union_right.trans hu,hT.1.1⟩,hT.1.2⟩

theorem polygon_point_finite (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k) :
    (pointOrderSet P (h*k)).Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [polygon_point_count hp ho hk]
  exact (Nat.mul_pos ho.1 (Nat.totient_pos.mpr hk)).ne'

theorem polygon_new_count (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k) :
    (pointOrderSet P (h*k) \ (P : Set ℂ)).ncard =
      h * k.totient - (if k = 1 then P.card else 0) := by
  by_cases he : k = 1
  · have hs : (P : Set ℂ) ⊆ pointOrderSet P (h*k) := by
      intro z hz
      change ExactOrder (insert z P) (h*k)
      rwa [insert_eq_of_mem hz,he,mul_one]
    rw [Set.ncard_sdiff hs P.finite_toSet,
      polygon_point_count hp ho hk,Set.ncard_coe_finset,ite_eq_left he]
  have hs : pointOrderSet P (h*k) \ (P : Set ℂ) = pointOrderSet P (h*k) := by
    apply Set.Subset.antisymm Set.sdiff_subset
    intro z hz
    refine ⟨hz,fun hz' => ?_⟩
    have hz'' : ExactOrder P (h*k) := by
      change ExactOrder (insert z P) (h*k) at hz
      rwa [insert_eq_of_mem hz'] at hz
    exact he (polygon_factor_unique ho.1 hz'' (by rwa [mul_one]))
  rw [hs,polygon_point_count hp ho hk,ite_eq_right he,Nat.sub_zero]

end BandGap

end Directions
