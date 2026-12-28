module

public import Directions.Margin.ChordUniformExact

/-!
# A uniform bound of 576 ordered pairs per length off the circular alternatives
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord
open scoped Classical Pointwise
variable {P A : Finset ℂ} {h : ℕ} {F : PlaneMap}

theorem jamison_centred_pairs (hf : RimSpectrum.Central P h) (ho : ¬WithCentre P) :
    BoundedPairs P 76 :=
  centred_pairs hf ho

theorem jamison_rooted_pairs (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (layerBound (lines P).card) :=
  rooted_pairs hf hn ho

theorem jamison_rotated_pairs (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (4*layerBound h) :=
  rotated_pairs hf hn ho

theorem jamison_conic_distance_law (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) : DistanceLaw P :=
  conic_law hg hs hc ha hn hm

theorem jamison_uniform_distance_law :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → DistanceLaw P :=
  uniform_law

end Directions
