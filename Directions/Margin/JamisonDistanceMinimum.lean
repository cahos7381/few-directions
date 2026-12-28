module

public import Directions.Margin.ChordMapMinimum

/-!
# The optimal lower bound and equality cases for distinct distances in the few-direction band
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord

theorem jamison_distance_minimum :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card →
      P.card/2 ≤ (lengths P).card ∧ ((lengths P).card = P.card/2 ↔ Extremal P) :=
  uniform_minimum

theorem jamison_distance_half :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card ≤ 3*P.card →
      P.card/2 ≤ (lengths P).card ∧ ((lengths P).card = P.card/2 ↔
        (∃ a b : ℂ, a ≠ 0 ∧ P = polygon a b P.card) ∨
        (Even P.card ∧ ∃ a b : ℂ, a ≠ 0 ∧ ∃ x ∈ polygon a b (P.card+1),
          P = (polygon a b (P.card+1)).erase x)) :=
  Chord.half_minimum

end Directions
