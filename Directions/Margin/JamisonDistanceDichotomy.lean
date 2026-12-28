module

public import Directions.Margin.ChordMapDichotomy

/-!
# Linear or quadratic distance growth near the sharp direction threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord

theorem jamison_distance_dichotomy :
    ∃ η : ℝ, 0 < η ∧ ∃ N k : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → Chord.Alternatives P (lines P).card k :=
  uniform_distances

theorem jamison_distance_precise :
    ∃ η : ℝ, 0 < η ∧ ∃ N k : ℕ, 0 < k ∧ ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card →
      ((lengths P).card = (lines P).card/2 ↔ OnRound P) ∧
      ((lengths P).card = (lines P).card/2+1 ↔ WithCentre P) ∧
      ((lengths P).card < P.card ↔ OnRound P ∨ WithCentre P) ∧
      (¬OnRound P → ¬WithCentre P → ThinCircles P ∧ BoundedPairs P k ∧
        P.card * (P.card - 1) ≤ k * (lengths P).card) :=
  uniform_precise

end Directions
