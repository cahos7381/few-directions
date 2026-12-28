module

public import Directions.Margin.Mantle27TorusFourRows

/-!
# Common-frequency estimate for the four ordered pairs of layers
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {A B C E : Finset (ℂ × ℂ)} {h : ℕ} {g d e f D : ℂ}

/-- Two distinct source cosets, counted in the product and quotient coordinates. -/
theorem torsion_four_132 (hh : 0 < h) (hg : ‖g‖=1) (hg' : g^(8*h) ≠ 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (ha : ∀ p ∈ A, p.1^h=1 ∧ p.2^h=1)
    (hb : ∀ p ∈ B, p.1^h=1 ∧ p.2^h=(g^2)^h)
    (hc : ∀ p ∈ C, p.1^h=g^h ∧ p.2^h=g^h)
    (he : ∀ p ∈ E, p.1^h=(g⁻¹)^h ∧ p.2^h=g^h)
    (hl : ∀ p ∈ A ∪ B ∪ C ∪ E,
      ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    A.card + B.card + C.card + E.card ≤ 132 := by
  let Q : Dyadic.Quad := ⟨-d/D,-e/D,-f/D,div_ne_zero (neg_ne_zero.mpr hd) hD,
    div_ne_zero (neg_ne_zero.mpr hf) hD⟩
  have law {S : Finset (ℂ × ℂ)} {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
      (hs : S ⊆ A ∪ B ∪ C ∪ E) (ht : ∀ p ∈ S, p.1^h=u^h ∧ p.2^h=v^h) :
      Q.Row S h u v := by
    refine ⟨hh,hu,hv,fun p hp => (ht p hp).1,fun p hp => (ht p hp).2,?_⟩
    intro p hp
    have hx : p.1 ≠ 0 := by
      intro hn
      have hv := (ht p hp).1
      rw [hn,zero_pow hh.ne'] at hv
      exact pow_ne_zero h (unit_ne hu) hv.symm
    apply (Q.rect hx).mpr
    simp only [Q]
    field_simp
    linear_combination -hl p (hs hp)
  apply Dyadic.Quad.four_rows (Q:=Q) hg'
  · apply law norm_one norm_one (by grind)
    simpa only [one_pow] using ha
  · apply law norm_one (by rw [norm_pow,hg,one_pow]) (by grind)
    simpa only [one_pow] using hb
  · exact law hg hg (by grind) hc
  exact law (by rw [norm_inv,hg,inv_one]) hg (by grind) he

end Directions.Biquad
