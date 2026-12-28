module

public import Directions.Occupancy.OccupancyParity

/-!
# The parity-refined interior bound and congruences for six vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Occupancy

open scoped Classical
variable {P V : Finset ℂ}

theorem refined (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card)
    (hc : marked V = ∅) :
    (inner P V).card ≤ (V.card-2)*(((lines P).card-P.card)/2) := by
  have h := balance hg hs hn
  rw [hc,card_empty] at h
  generalize h₀ : (lines P).card-P.card = k at *
  rcases Nat.even_or_odd k with he|ho
  · have ht : k = 2*(k/2) := by rw [Nat.even_iff] at he;omega
    rw [ht,mul_left_comm] at h
    omega
  have hl := parity hg hs hc (by rwa [h₀])
  have ht : k = 2*(k/2)+1 := by rw [Nat.odd_iff] at ho;omega
  rw [ht,mul_add,mul_one,mul_left_comm] at h
  omega

theorem hex_refined (hg : General P) (hn : (P \ innerPoints P).card = 6) :
    P.card ≤ 4*(((lines P).card-P.card)/2)+6 := by
  have hs := sdiff_subset (s:=P) (t:=innerPoints P)
  have h := refined hg hs (by omega) (clean Subset.rfl)
  rw [border_inner (card_pos.mp (by omega)) hs Subset.rfl,card_sdiff_of_subset hs,hn] at h
  omega

theorem hex_residue (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    P.card % 4 ≠ 3 ∧
    (P.card % 4 = 0 → 2*(lines P).card+4 = 3*P.card) ∧
    (P.card % 4 = 1 → 2*(lines P).card+5 = 3*P.card) ∧
    (P.card % 4 = 2 → 2*(lines P).card+4 = 3*P.card ∨
      2*(lines P).card+6 = 3*P.card) := by
  have hs := card_le_card (sdiff_subset (s:=P) (t:=innerPoints P))
  have hr := hex_refined hg hn
  have hd := hex_size hg hn hm
  omega

theorem hull_seven (hg : General P) (hn : 9 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hr : P.card % 4 = 3) :
    7 ≤ (P \ innerPoints P).card := by
  have hl := hull_six hg hn hm
  by_contra! he
  exact (hex_residue hg (by omega) hm).1 hr

end Occupancy

end Directions
