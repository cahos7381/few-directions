module

public import Directions.Reduction.UngarDirection
public import Directions.Reduction.JamisonClusters

/-!
# Unweighted and weighted directions with arbitrary collinearities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Occupancy

variable {P V : Finset ℂ} {w M : ℂ → ℕ} {F : ℂ → Finset ℂ}

theorem jamison_ungar (hn : ¬Collinear ℝ (P : Set ℂ)) :
    2*(P.card/2) ≤ (lines P).card := by
  rw [card_lines]
  exact Ungar.direction hn

theorem jamison_weighted (hn : ¬Collinear ℝ (P : Set ℂ)) (hm : capacity P w M) :
    8*(∑ x∈P, w x) ≤ 5*(∑ d∈codes P, M d) :=
  Ungar.weighted hn hm

theorem jamison_clusters (hg : General P) (hn : ¬Collinear ℝ (V : Set ℂ))
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P) :
    8*(∑ x∈V, w x) ≤ 5*((lines P).card + (lines V).card) :=
  clusters hg hn (Ungar.ordinary V) hr hd hs

end Directions
