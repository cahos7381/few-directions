module

public import Directions.Margin.Mantle27TorusEightyEight

/-!
# Eighty-eight torsion solutions for a product of two quadratics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Biquad Directions.Torsion
variable {a b c d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

theorem jamison_torsion_arcs_88 (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 88 :=
  torsion_arcs_88 hh ha hc hd hf hD hArc hPQ

theorem jamison_torsion_pairs_88 (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 88 :=
  torsion_pairs_88 hh ha hc hd hf hD hx hy hPQ

end Directions
