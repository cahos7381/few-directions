module

public import Addenda.Angles.ChordRim28Spectra

/-!
# Odd cases up to 1.502 with caps of 5, 10 or 26 unordered pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord Chord.RotatedRim Chord.Four
open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}


theorem jamison_rim_sixteen (hF : ¬round F) (ho : Odd h) :
    BoundedPairs ((rim h).image F) 16 :=
  RotatedRim.rim_limit hF ho

theorem jamison_centred_twenty (hf : RimSpectrum.Central P h) (ho : ¬WithCentre P) :
    BoundedPairs P 20 :=
  RotatedRim.odd_centred_pairs hf ho

theorem jamison_odd_1502 :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card → Odd (lines P).card → ¬OnRound P → ¬WithCentre P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ RotatedRim.bound 5 P.card (lines P).card) ∧
        P.card * (P.card-1) ≤ 2 * RotatedRim.bound 5 P.card (lines P).card * (lengths P).card :=
  RotatedRim.explicit Five.five (by decide)

end Directions
