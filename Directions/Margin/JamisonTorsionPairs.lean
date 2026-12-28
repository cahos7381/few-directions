module

public import Directions.Margin.HingeTorsion

/-!
# An absolute bound on simultaneous torsion solutions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Biquad
variable {a b c d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

theorem jamison_torsion_pairs (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ roots h) (hy : ∀ p ∈ S, p.2 ∈ roots h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ torusBound :=
  torsion_pairs hh ha hc hd hf hD hx hy hPQ

end Directions
