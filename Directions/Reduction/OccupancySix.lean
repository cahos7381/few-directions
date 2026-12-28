module

public import Directions.Reduction.OccupancySaturation

/-!
# Residues and saturated triangles in a hexagonal hull
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem seven_mod_four (hg : General P) (hn : 7 ≤ P.card) (hr : P.card % 4 = 3)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    7 ≤ (P \ innerPoints P).card := by
  have h := quota_hull hg (by omega)
  have hq := sharp_quota hm
  by_contra! hh
  have he := Nat.mul_le_mul_right (quota P) (show (P \ innerPoints P).card-2 ≤ 4 by omega)
  omega

theorem hex_quota (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    quota P = P.card / 4 - 1 ∧
      slack P (P \ innerPoints P) + P.card % 4 = 2 := by
  have hs := sdiff_subset (s:=P) (t:=innerPoints P)
  have hc := card_le_card hs
  have h := quota_hull hg (by omega)
  have hq := sharp_quota hm
  unfold slack
  rw [border_inner (card_pos.mp (by omega)) hs Subset.rfl,card_sdiff_of_subset hs,hn]
  rw [hn] at h
  omega

theorem hex_subpolygon (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hs : V ⊆ P \ innerPoints P) (hv : 3 ≤ V.card) :
    (inner P V).card ≤ (V.card-2)*(P.card / 4 - 1) ∧
    (V.card-2)*(P.card / 4 - 1) + P.card % 4 ≤ (inner P V).card + 2 := by
  obtain ⟨hq,hh⟩ := hex_quota hg hn hm
  have ht := sdiff_subset (s:=P) (t:=innerPoints P)
  have h := slack_mono hg ht hs hv
  rw [← hq]
  refine ⟨quota_bound hg (hs.trans ht) hv,?_⟩
  have : slack P V = (V.card-2)*quota P - (inner P V).card := rfl
  omega

theorem hex_exact (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hs : V ⊆ P \ innerPoints P)
    (hv : V.card = 3) (hr : P.card % 4 = 2) :
    4*(inner P V).card + 6 = P.card := by
  obtain ⟨h₁,h₂⟩ := hex_subpolygon hg hn hm hs hv.ge
  have hc := card_le_card (sdiff_subset (s:=P) (t:=innerPoints P))
  rw [hv] at h₁ h₂
  omega

end Occupancy
end Directions
