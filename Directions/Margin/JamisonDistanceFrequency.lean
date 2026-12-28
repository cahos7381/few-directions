module

public import Directions.Margin.ChordUniformFrequencyLaw

/-!
# Three residue classes of distance multiplicity in the sharp range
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

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

theorem jamison_separated_layers (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) (hs : separated G h) :
    (edges ((G * roots h).image F) r).card ≤
      G.card * (alongBound h + (G.card-1)*acrossBound h) :=
  separated_layers hF hr hh hu hs

theorem jamison_rooted_bound (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (alongBound (lines P).card) :=
  rooted_bound hf hn ho

theorem jamison_rotated_bound (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (bothBound h) :=
  rotated_bound hf hn ho

theorem jamison_frequency_bounds (n m : ℕ) : alongBound m ≤ frequency n m ∧
    frequency n m ≤ 344 :=
  frequency_bounds n m

theorem jamison_strict_frequency :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬OnRound P →
      BoundedPairs P (alongBound (lines P).card) ∧
      P.card * (P.card-1) ≤ alongBound (lines P).card * (lengths P).card :=
  strict_frequency

theorem jamison_conic_frequency_law (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) : FrequencyLaw P :=
  conic_frequency_law hg hs hc ha hn hm

theorem jamison_uniform_frequency_law :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → FrequencyLaw P :=
  uniform_frequency_law

end Directions
