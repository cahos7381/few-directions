module

public import Directions.Margin.Mantle27BiquadX

/-!
# The eight-point bound on a monomial fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Biquad
variable {a b c d e f D k : ℂ} {i j : ℕ} {S : Finset (ℂ × ℂ)}

theorem jamison_biquad
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hi : i ≤ 2) (hj : j ≤ 2) (hij : 0 < i+j)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2)
    (hk : ∀ p ∈ S, p.1^i*p.2^j = k) :
    S.card ≤ 8 :=
  card_le_eight ha hc hd hf hD hi hj hij hx hy hPQ hk

end Directions
