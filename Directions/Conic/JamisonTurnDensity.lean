module

public import Directions.Conic.LoomDensity
public import Directions.Conic.JamisonCompletion

/-!
# Low turn density imply conic concentration and rigidity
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

theorem jamison_turn_cost_pos : 0 < Sectors.Fixed.cost := Sectors.Fixed.cost_pos

theorem jamison_turn_density_conic (hp : Regular P) (hn : Sectors.Fixed.cutoff ≤ P.card)
    (hk : Sectors.Fixed.cost*(Sectors.turns P).card ≤ P.card^2) (hm : (lines P).card ≤ 2*P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+2 ∧
      ∀ B ⊆ P, OnConic B → 6 < B.card → B ⊆ X :=
  turn_density_principal hp hn hk hm

theorem jamison_turn_density (hp : Regular P) (hn : Sectors.Fixed.cutoff ≤ P.card)
    (hk : Sectors.Fixed.cost*(Sectors.turns P).card ≤ P.card^2)
    (hm : 2*(lines P).card+3 < 3*P.card) : fits P :=
  turn_density_rigid hp hn hk hm

theorem jamison_turn_density_every (hg : General P) (hn : Sectors.Fixed.cutoff ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card) (hf : ¬fits P)
    (hx : Set.InjOn Complex.re (↑(P.image F) : Set ℂ)) :
    P.card^2 < Sectors.Fixed.cost*(Sectors.turns (P.image F)).card := by
  by_contra! hk
  have hp : Regular (P.image F) := ⟨hg.image_affine F,hx⟩
  have hc := card_image_of_injective P F.injective
  have hd := card_lines_affine F P
  obtain ⟨G,hG⟩ := turn_density_rigid hp (by rw [hc];exact hn)
    (by rw [hc];exact hk) (by rw [hc,hd];exact hm)
  rw [hd,image_image] at hG
  exact hf ⟨F.trans G,hG⟩

end Directions
