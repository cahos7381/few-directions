module

public import Directions.Margin.Mantle27TorusRim

/-!
# Odd-order product coordinates for one, two and quarter-turned layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Biquad Directions.Torsion
variable {u d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

theorem jamison_torsion_scaled_odd (hh : 0 < h) (ho : Odd h)
    (hu : u ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ if u = 1 then 12 else 16 :=
  torsion_scaled_odd hh ho hu hd hf hD hx hy hPQ

theorem jamison_torsion_rim_28 {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D : ℂ}
    (hh : 0 < h) (ho : Odd h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hs : ∀ p ∈ S, p.1^h = 1 ∧ (p.2^h = 1 ∨ p.2^h = -1) ∨
      (p.1^h)^2 = -1 ∧ p.2^h = Complex.I^h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 28 :=
  torsion_rim_28 hh ho hd hf hD hs hPQ

end Directions
