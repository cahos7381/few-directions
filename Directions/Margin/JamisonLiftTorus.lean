module

public import Directions.Margin.Mantle27TorusOrder

/-!
# The double-root torsion bound at arbitrary order and two refinements
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Biquad
open Directions.Torsion
variable {S : Finset (ℂ × ℂ)} {h m : ℕ} {d e f D u : ℂ}

theorem jamison_torsion_twin_arcs_48 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 48 :=
  torsion_twin_arcs_48 hh hd hf hD hArc hPQ

theorem jamison_torsion_scaled_48 (hh : 0 < h) (hu : ‖u‖ = 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 48 :=
  torsion_scaled_48 hh hu hd hf hD hx hy hPQ

theorem jamison_torsion_scaled_even_38 (hh : 0 < h) (heven : Even h)
    (hu : ‖u‖ = 1) (hu' : (u^h)^2 ≠ 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 38 :=
  torsion_scaled_even_38 hh heven hu hu' hd hf hD hx hy hPQ

theorem jamison_torsion_scaled_twice (hm : Odd m) (hu : u ≠ 0)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots (2*m)) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots (2*m))
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 32 :=
  torsion_scaled_twice hm hu hd hf hD hx hy hPQ

end Directions
