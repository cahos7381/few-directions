module

public import Directions.Margin.ChordMapCount

/-!
# Distance multiplicities on affine images of regular layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord
open scoped Classical Pointwise
variable {P G : Finset ℂ} {h k : ℕ} {r : ℝ} {F : PlaneMap}

theorem jamison_layer_multiplicity (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) (hs : P ⊆ insert 0 (G * roots h)) :
    (edges (P.image F) r).card ≤ G.card * G.card * (2 * Biquad.torusBound) + 8 :=
  layer_multiplicity hF hr hh hu hs

theorem jamison_quadratic_count {k : ℕ} (hp : BoundedPairs P k) :
    P.card * (P.card - 1) ≤ k * (lengths P).card :=
  quadratic_count hp

theorem jamison_round_lengths (hr : round F) (P : Finset ℂ) :
    (lengths (P.image F)).card = (lengths P).card :=
  lengths_map hr P

end Directions
