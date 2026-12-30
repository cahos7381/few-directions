module

public import Addenda.Angles.ChordUniformPentagonalExample

/-!
# A sharp pinned multiplicity theorem with infinitely many odd-order examples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord
open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

variable {N : ℕ}

theorem jamison_strict_pinned :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬OnRound P →
      ∀ v : ℂ, (∀ r, (neighbours P v r).card ≤ 4) ∧
      (P.erase v).card ≤ 4*(pinnedLengths P v).card :=
  strict_pinned

theorem jamison_fifth_example (hh : 0 < h) (hd : 5 ∣ h) :
    ∃ P : Finset ℂ, P.card = h ∧ (lines P).card = h ∧ General P ∧ ¬OnRound P ∧
      2*(lines P).card+3 < 3*P.card ∧
      ∃ v ∈ P, (neighbours P v (Real.sqrt 5)).card = 4 ∧
        8 ≤ (edges P (Real.sqrt 5)).card :=
  fifth_example hh hd

theorem jamison_odd_fifth_examples (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ (lines P).card = P.card ∧ Odd (lines P).card ∧
      General P ∧ ¬OnRound P ∧ 2*(lines P).card+3 < 3*P.card ∧
      ∃ v ∈ P, (neighbours P v (Real.sqrt 5)).card = 4 ∧
        8 ≤ (edges P (Real.sqrt 5)).card :=
  odd_fifth_examples N

end Directions
