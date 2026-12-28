module

public import Directions.Margin.ChordFourPairs

/-!
# A symmetric-square bound for distances in two rotated polygons and in the uniform band
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord Chord.Four
open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}


theorem jamison_mem_unordered :
    Sym2.mk x y ∈ unordered P r ↔ x ∈ P ∧ y ∈ P ∧ x ≠ y ∧ ‖x-y‖ = r :=
  mem_unordered

theorem jamison_count_twice (P : Finset ℂ) (r : ℝ) :
    (edges P r).card = 2 * (unordered P r).card :=
  count_twice P r

theorem jamison_polygon_pairs (hF : ¬round F) (hr : 0 < r) (hh : 0 < h) (hs : P ⊆ roots h) :
    (unordered (P.image F) r).card ≤ if Odd h then 6 else if 4 ∣ h then 36 else 28 :=
  polygon_pairs hF hr hh hs

theorem jamison_two_coset_pairs (hF : ¬round F) (hr : 0 < r) (hh : 0 < h) (hg : ‖g‖ = 1)
    (hs : P ⊆ layers g h 2) : (unordered (P.image F) r).card ≤ min (Universal.bothBound h / 2) 132 :=
  two_coset_pairs hF hr hh hg hs

theorem jamison_strict_pairs :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬OnRound P →
      ∀ r : ℝ, 0 < r → (unordered P r).card ≤
        if Odd (lines P).card then 6 else if 4 ∣ (lines P).card then 36 else 28 :=
  strict_pairs

theorem jamison_quota_bounds (n m : ℕ) : Universal.alongBound m ≤ quota n m ∧ quota n m ≤ 264 :=
  quota_bounds n m

theorem jamison_conic_capped (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) : CappedLaw P :=
  conic_capped hg hs hc ha hn hm

theorem jamison_uniform_capped :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → CappedLaw P :=
  uniform_capped

theorem jamison_uniform_pairs :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → ¬OnRound P → ¬WithCentre P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ 132) ∧
      P.card * (P.card-1) ≤ 264 * (lengths P).card :=
  uniform_pairs

end Directions
