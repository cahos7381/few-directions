module

public import Directions.Margin.ChordBoundTorsion

/-!
# Arbitrary rotations, all subsets of affine regular polygons, and the bound in the sharp range
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord hiding alongBound acrossBound bothBound frequency frequency_bounds strict_frequency
  conic_frequency_law FrequencyLaw uniform_frequency_law
open Chord.Universal
open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}


theorem jamison_universal_layers (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) :
    (edges ((G * roots h).image F) r).card ≤
      G.card * (alongBound h + (G.card-1)*acrossBound h) :=
  universal_layers hF hr hh hu

theorem jamison_torsion_layers (hF : ¬round F) (hh : 0 < h)
    (hm : 0 < m) (ht : ∀ a ∈ G, a^m = 1) (hs : P ⊆ G * roots h) :
    BoundedPairs (P.image F) (alongBound (m*h)) :=
  torsion_layers hF hh hm ht hs

theorem jamison_torsion_multiplicity (hF : ¬round F) (hh : 0 < h)
    (hm : 0 < m) (ht : g^m = 1)
    (hs : P ⊆ Turn.Petals.layers g h 2) :
    BoundedPairs (P.image F) 72 :=
  torsion_multiplicity hF hh hm ht hs

theorem jamison_polygon_bound (hF : ¬round F) (hh : 0 < h) (hs : P ⊆ roots h) :
    BoundedPairs (P.image F) 72 ∧
    P.card * (P.card-1) ≤ 72 * (lengths (P.image F)).card :=
  polygon_bound hF hh hs

theorem jamison_universal_bound (n m : ℕ) : alongBound m ≤ frequency n m ∧
    frequency n m ≤ 288 :=
  frequency_bounds n m

theorem jamison_strict_universal :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬OnRound P →
      BoundedPairs P (alongBound (lines P).card) ∧
      P.card * (P.card-1) ≤ alongBound (lines P).card * (lengths P).card :=
  strict_frequency

theorem jamison_conic_universal (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) : FrequencyLaw P :=
  conic_frequency_law hg hs hc ha hn hm

theorem jamison_uniform_universal :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → FrequencyLaw P :=
  uniform_frequency_law

end Directions
