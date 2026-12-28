module

public import Directions.Margin.Trace27ChordSpectrum

/-!
# Exact Euclidean distance counts in the three circular cases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord Turn Turn.Petals
open scoped Pointwise Classical
variable {P : Finset ℂ} {h m : ℕ} {g : ℂ}

theorem jamison_chord_regular (hs : P ⊆ roots m) (hm : 5*m ≤ 8*P.card) (hn : 2000 ≤ P.card) :
    (lengths P).card = m/2 :=
  lengths_roots hs hm hn

theorem jamison_chord_layers (hs : P ⊆ layers g h 2) (hg : ‖g‖ = 1)
    (hd : Shapes.Distinct (g^h) 4) (hm : 5*(3*h) ≤ 8*P.card)
    (hn : 2000 ≤ P.card) (hh : 0 < h) :
    (lengths P).card = 3*h/2 :=
  lengths_layers hs hg hd hm hn hh

theorem jamison_chord_model (ho : Odd h) (h₀ : 0 ∈ P) (hs : P ⊆ model h)
    (hm : 5*(3*h) ≤ 8*P.card) (hn : 2000 ≤ P.card) :
    (lengths P).card = 3*h/2 + 1 :=
  lengths_model ho h₀ hs hm hn

end Directions
