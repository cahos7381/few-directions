module

public import Lift30.Background.Orders.SightCharacter

/-!
# A rational direction graph and a dichotomy at the sharp bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Sight

/-- Only general position is used here. The count includes both orientations. -/
theorem jamison_rational_graph (hg : General P) (ht : ∀ h : ℕ, 0<h → Sight.thin P h k) :
    (countPairs P - P.card*(3*(k+2)))^3 ≤ P.card^5 * Sight.charge := by
  obtain ⟨h,hh,he⟩ := pair_order P
  rw [he]
  exact Sight.graph hg hh (ht _ hh)

theorem jamison_rational_gap (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    (countPairs P)^3 ≤ P.card^5 * Sight.constant ∨
      (∃ u v : ℂ, u≠0 ∧ ∀ z∈P, v+u*z ∈ roots (lines P).card) ∧
      rationalCodes P = codes P ∧ countPairs P = P.card*(P.card-1) :=
  or_iff_not_imp_left.mpr (fun he => jump hg hn hm (lt_of_not_ge he))

theorem jamison_rational_density (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hk : k^3*Sight.constant < P.card) (he : P.card^2 ≤ k*countPairs P) :
    Sight.orient P := Sight.density hg hn hm hk he

theorem jamison_rational_fraction (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hk : (3*k)^3*Sight.constant < P.card)
    (hr : (k+1)*(lines P).card ≤ 3*k*(rationalCodes (P.image F)).card) :
    ∃ G : PlaneMap, P.image G ⊆ roots (lines P).card :=
  many_in_chart hg hn hm hk hr

theorem jamison_rational_amplification (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (he : P.card^5*Sight.constant <
      (max (P.card*((rationalCodes P).card-slack P))
        ((rationalCodes P).card*(P.card-2*slack P)))^3) :
    Sight.orient P := Sight.amplification hg hn hm he

theorem jamison_rational_criterion (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hc : 8*Sight.constant < P.card) :
    (∃ G : PlaneMap, P.image G ⊆ roots (lines P).card) ↔
      ∃ F : PlaneMap, P.card^5*Sight.constant < (countPairs (P.image F))^3 :=
  Sight.criterion hg hn hm hc

end Directions
