module

public import Directions.Occupancy.OccupancyResidue

/-!
# A direction deficit identity on every marked subset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Occupancy

variable {P V : Finset ℂ}

theorem jamison_occupancy (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) :
    debt P V + 2*(inner P V).card + (marked V).card =
      (V.card-2)*((lines P).card-P.card) :=
  balance hg hs hn

theorem jamison_occupancy_odd (hg : General P) (hs : V ⊆ P) (hc : marked V = ∅)
    (ho : Odd ((lines P).card-P.card)) : (V \ skipped P V).card ≤ 2 :=
  unskipped hg hs hc ho

theorem jamison_occupancy_refined (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card)
    (hc : marked V = ∅) :
    (inner P V).card ≤ (V.card-2)*(((lines P).card-P.card)/2) :=
  refined hg hs hn hc

theorem jamison_hull_six (hg : General P) (hn : 9 ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    6 ≤ (P \ innerPoints P).card ∧
    (P.card % 4 = 3 → 7 ≤ (P \ innerPoints P).card) :=
  ⟨hull_six hg hn hm,hull_seven hg hn hm⟩

theorem jamison_hull_triangle (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hs : V ⊆ P \ innerPoints P) (hv : V.card = 3) :
    P.card ≤ 4*(inner P V).card + 12 ∧ 4*(inner P V).card + 4 ≤ P.card :=
  hex_triangle hg hn hm hs hv

end Directions
