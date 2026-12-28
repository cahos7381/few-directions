module

public import Directions.Margin.Breeze28Frequency

/-!
# Complete classification and distance gap up to 751 n / 500
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap BandGap.Breeze Wiring.Sectors RimSpectrum Chord Chord.Four
open scoped Classical

theorem jamison_moving_budget : Budget :=
  Breeze.budget

theorem jamison_principal_1502 :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ 1.502 * P.card → Chief P 2 :=
  Breeze.chief

theorem jamison_classification_1502 : ∃ N : ℕ, Conclusions (1/500) N :=
  Breeze.classification

theorem jamison_exceptions_1502 :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → ∀ m : ℕ, 500*m ≤ 751*P.card →
      ((General P ∧ (lines P).card = m ∧ ¬Jet.fits P) ↔
        ∃ h, m = 3*h ∧ (Circular P h ∨ Central P h)) :=
  Breeze.exceptional

theorem jamison_spectrum_1502 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 500*m ≤ 751*n →
      ((∃ P : Finset ℂ, P.card = n ∧ General P ∧ (lines P).card = m ∧ ¬Jet.fits P) ↔
        3 ∣ m ∧ 3*(2*(n/4)+min 1 (n%4)) ≤ m) :=
  Breeze.counts

theorem jamison_distance_law_1502 :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card → CappedLaw P :=
  Breeze.capped

theorem jamison_pairs_1502 :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card → ¬OnRound P → ¬WithCentre P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ 132) ∧
      P.card * (P.card-1) ≤ 264 * (lengths P).card :=
  Breeze.distances

end Directions
