module

public import Directions.Margin.Mantle27TorusFour

/-!
# The four source cosets share one quadratic factor
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Biquad
variable {A B C E : Finset (ℂ × ℂ)} {h : ℕ} {g d e f D : ℂ}

theorem jamison_four_torus (hh : 0 < h) (hg : ‖g‖=1) (hg' : g^(8*h) ≠ 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (ha : ∀ p ∈ A, p.1^h=1 ∧ p.2^h=1)
    (hb : ∀ p ∈ B, p.1^h=1 ∧ p.2^h=(g^2)^h)
    (hc : ∀ p ∈ C, p.1^h=g^h ∧ p.2^h=g^h)
    (he : ∀ p ∈ E, p.1^h=(g⁻¹)^h ∧ p.2^h=g^h)
    (hl : ∀ p ∈ A ∪ B ∪ C ∪ E,
      ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    A.card + B.card + C.card + E.card ≤ 132 :=
  torsion_four_132 hh hg hg' hd hf hD ha hb hc he hl

end Directions
