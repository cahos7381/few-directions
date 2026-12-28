module

public import Directions.Margin.ChordUniformOddFrequency

/-!
# Distance bounds in the odd direction regime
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
variable {A G : Finset ℂ}

theorem jamison_odd_layers (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) :
    (edges ((G * roots h).image F) r).card + 4*G.card ≤ G.card * G.card * 16 :=
  odd_layers hF hr ho hu

theorem jamison_odd_rooted_pairs (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬OnRound P)
    (hod : Odd (lines P).card) :
    BoundedPairs P 12 :=
  odd_rooted_pairs hf hn ho hod

theorem jamison_odd_rotated_pairs (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P)
    (hod : Odd h) :
    BoundedPairs P 56 :=
  odd_rotated_pairs hf hn ho hod

theorem jamison_odd_centred_pairs (hf : RimSpectrum.Central P h) (ho : ¬WithCentre P) :
    BoundedPairs P 32 :=
  odd_centred_pairs hf ho

theorem jamison_odd_conic_frequency (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) (ho : Odd (lines P).card)
    (hr : ¬OnRound P) (hw : ¬WithCentre P) : OddDistanceLaw P :=
  odd_conic_frequency hg hs hc ha hn hm ho hr hw

theorem jamison_odd_uniform_frequency :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → Odd (lines P).card →
      ¬OnRound P → ¬WithCentre P → OddDistanceLaw P :=
  odd_uniform_frequency

theorem jamison_strict_odd_twelve :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → Odd (lines P).card → ¬OnRound P →
      BoundedPairs P 12 ∧ P.card * (P.card-1) ≤ 12 * (lengths P).card :=
  strict_odd_twelve

end Directions
