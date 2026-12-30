module

public import Addenda.Angles.ChordFiveStrict

/-!
# Five equal chords in odd polygons, four with odd reflection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord Chord.Five Chord.Four
open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}


theorem jamison_odd_phases_ten (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) :
    (edges ((G * roots h).image F) r).card + 16*G.card ≤ G.card * G.card * 16 + 10*G.card :=
  many five hF hr ho hu

theorem jamison_odd_aligned_eight {n : ℕ} (hn : Odd n) (hax : reflection F 1 ^ n = 1)
    (hF : ¬round F) (ho : Odd h) (hs : P ⊆ roots h) : BoundedPairs (P.image F) 8 :=
  reflected hn hax hF ho hs

theorem jamison_odd_polygon_five (hF : ¬round F) (ho : Odd h) (hs : P ⊆ roots h)
    (r : ℝ) (hr : 0 < r) : (unordered (P.image F) r).card ≤ 5 :=
  polygon five hF ho hs r hr

theorem jamison_strict_odd_five :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → Odd (lines P).card → ¬OnRound P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ 5) ∧
        P.card * (P.card-1) ≤ 10 * (lengths P).card :=
  Five.strict five

theorem jamison_odd_exact_four_examples (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ (lines P).card = P.card ∧ Odd (lines P).card ∧
      General P ∧ ¬OnRound P ∧ 2*(lines P).card+3 < 3*P.card ∧
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ 4) ∧
      (unordered P (Real.sqrt 5)).card = 4 :=
  Five.lower N

end Directions
