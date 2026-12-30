module

public import Directions.Conic.SectorMass
public import Directions.Conic.JamisonCompletion

/-!
# Low turn counts imply conic concentration and rigidity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Wiring.Sectors

theorem jamison_turns_conic (hp : Regular P) (hn : Sectors.threshold ≤ P.card)
    (hk : Rcost7*(Sectors.turns P).card^7 ≤ P.card^11) (hm : (lines P).card ≤ 2*P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+2 ∧
      ∀ B ⊆ P, OnConic B → 6 < B.card → B ⊆ X :=
  turn_principal_eleven hp hn hk hm

theorem jamison_turns (hp : Regular P) (hn : Sectors.threshold ≤ P.card)
    (hk : Rcost7*(Sectors.turns P).card^7 ≤ P.card^11)
    (hm : 2*(lines P).card+3 < 3*P.card) : fits P :=
  turn_rigid_eleven hp hn hk hm

theorem jamison_turns_every (hg : General P) (hn : Sectors.threshold ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card) (hf : ¬fits P)
    (hx : Set.InjOn Complex.re (↑(P.image F) : Set ℂ)) :
    P.card^11 < Rcost7*(Sectors.turns (P.image F)).card^7 := by
  by_contra! hk
  have hp : Regular (P.image F) := ⟨hg.image_affine F,hx⟩
  have hc := card_image_of_injective P F.injective
  have hd := card_lines_affine F P
  obtain ⟨G,hG⟩ := turn_rigid_eleven hp (by rw [hc];exact hn)
    (by rw [hc];exact hk) (by rw [hc,hd];exact hm)
  rw [hd,image_image] at hG
  exact hf ⟨F.trans G,hG⟩

end Directions
