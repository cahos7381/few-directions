module

public import Directions.Reduction.OccupancyStep

/-!
# The occupancy discrepancy of a subpolygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem border_three (hg : General P) (hn : 3 ≤ P.card) : 3 ≤ (P \ innerPoints P).card := by
  by_contra! h
  obtain ⟨V,ht,hs,hv⟩ := exists_subsuperset_card_eq (sdiff_subset (s:=P) (t:=innerPoints P))
    (show (P \ innerPoints P).card ≤ 2 by omega) (by omega)
  have hi := hg.hull_interior hn
  rw [border_hull (card_pos.mp (by omega)) hs ht,interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ ℂ ℂ] at hi
  have hc : Collinear ℝ (V : Set ℂ) := by
    obtain ⟨x,y,-,rfl⟩ := card_eq_two.mp hv
    rw [coe_insert,coe_singleton]
    exact collinear_pair ..
  rw [collinear_iff_finrank_le_one,hi,finrank_top,Complex.finrank_real_complex] at hc
  omega

/-- The shortfall from the maximal number allowed by the triangle quota. -/
def slack (P V : Finset ℂ) := (V.card-2)*quota P - (inner P V).card

theorem slack_mono (hg : General P) (hs : S ⊆ P) (ht : V ⊆ S) (hn : 3 ≤ V.card) :
    slack P V ≤ slack P S := by
  have h := growth hg hs ht hn
  have hc := card_le_card ht
  unfold slack
  rw [show S.card-2 = (S.card - V.card) + (V.card-2) by omega,add_mul]
  omega

theorem quota_hull (hg : General P) (hn : 3 ≤ P.card) :
    P.card ≤ (P \ innerPoints P).card + ((P \ innerPoints P).card-2)*quota P := by
  have hs := sdiff_subset (s:=P) (t:=innerPoints P)
  have hv := border_three hg hn
  have h := quota_bound hg hs hv
  rw [border_inner (card_pos.mp (by omega)) hs Subset.rfl,card_sdiff_of_subset hs] at h
  omega

theorem saturated (hg : General P) (hs : S ⊆ P) (ht : V ⊆ S) (hn : 3 ≤ V.card)
    (he : (inner P S).card = (S.card-2)*quota P) :
    (inner P V).card = (V.card-2)*quota P := by
  have h := slack_mono hg hs ht hn
  have hh := quota_bound hg (ht.trans hs) hn
  unfold slack at h
  omega

end Occupancy
end Directions
