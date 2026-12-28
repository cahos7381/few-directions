module

public import Directions.Occupancy.OccupancyIdentity

/-!
# Local restrictions on a six-vertex hull
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Occupancy

open scoped Classical
variable {P V : Finset ℂ} {n : ℕ}

theorem outside_lower (hg : General P) (hn : 3 ≤ (P \ innerPoints P).card) :
    2*(innerPoints P).card ≤ ((P \ innerPoints P).card-2)*((lines P).card-P.card) := by
  have hs := sdiff_subset (s:=P) (t:=innerPoints P)
  have hb := bound hg hs hn
  have hi : innerPoints P ⊆ P := fun x hx => (mem_inner.mp hx).1
  rw [border_inner (card_pos.mp (by omega)) hs Subset.rfl,Finset.sdiff_sdiff_eq_self hi] at hb
  omega

theorem hex_size (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    2*(lines P).card+4 ≤ 3*P.card ∧ 3*P.card ≤ 2*(lines P).card+6 ∧
      debt P (P \ innerPoints P) + 6*P.card = 4*(lines P).card+12 := by
  have hs := sdiff_subset (s:=P) (t:=innerPoints P)
  have ht := identity hg hs (by omega)
  rw [border_inner (card_pos.mp (by omega)) hs Subset.rfl,card_sdiff_of_subset hs,
    clean Subset.rfl,card_empty,hn] at ht
  have := card_le_card hs
  omega

theorem hex_subsets (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hs : V ⊆ P \ innerPoints P) (hv : 3 ≤ V.card) :
    2*(inner P V).card + (6-V.card)*((lines P).card-P.card) ≥ 2*(P.card-6) := by
  have ht := sdiff_subset (s:=P) (t:=innerPoints P)
  have hd := balance hg ht (by omega)
  rw [border_inner (card_pos.mp (by omega)) ht Subset.rfl,card_sdiff_of_subset ht,
    clean Subset.rfl,card_empty,hn] at hd
  have hb := balance hg (hs.trans ht) hv
  rw [clean hs,card_empty] at hb
  have hx := card_le_card hs
  have he : 6-V.card + (V.card-2) = 6-2 := by omega
  have he' := congrArg (fun z => z*((lines P).card-P.card)) he
  rw [add_mul] at he'
  have hm := debt_mono hs P
  omega

end Occupancy

end Directions
