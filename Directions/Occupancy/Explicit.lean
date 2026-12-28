module

public import Directions.Occupancy.ExtremalCounts
public import Directions.Occupancy.Statement

/-!
# Concrete bounds for the sufficient thresholds

The current numerical bound is an upper bound on the start of the eventual
range. It is intended for reproducibility, not as an estimate of a sharp
transition.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

theorem threshold_bound : threshold ≤ 10 ^ 54 := by decide +kernel

theorem explicit_minimum {n : ℕ} (hn : 10 ^ 54 ≤ n) :
    IsLeast (spectrum n) (6 * (n / 4) + 3) :=
  minimum (threshold_bound.trans hn)

theorem explicit_centred {P : Finset ℂ} {p : ℂ} (hg : General P) (hp : p ∈ P)
    (he : CentredEllipse P p) (hn : 18 ≤ P.card) :
    6 * (P.card / 4) + 3 ≤ (lines P).card := by
  exact centred_minimum_bound hg hp he hn

end Directions
