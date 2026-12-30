module

public import Lift30.Background.Rigidity.CloseEqualCentre

/-!
# The unique class of all noncentral four-vacancy exceptions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


def ExceptionalFour (P : Finset ℂ) :=
  OnEllipse P ∧ (lines P).card+4=2*P.card ∧ ¬FitsOrder P (lines P).card ∧
    ¬Critical.Central P ∧ Attained P 4

theorem crown_noncentral (hr : 1<r) (hd : 1<d) (ho : Odd d) (hz : IsPrimitiveRoot δ d) :
    ¬Critical.Central (crown r d δ) :=
  (crown_pair hr hd ho hz).no_centre hr (front_make hr hd ho hz).2

theorem triple_realized (hr : 1<r) (he : affineClass P=affineClass (tripleArc r)) :
    P.card=3*r+1 ∧ ExactOrder P (6*r) ∧ ExceptionalFour P := by
  have hz := base_prim (show 0<3 by decide)
  have hf : Pair (tripleArc r) r 3 (Margin.base 3) := crown_pair hr (by decide) (by decide) hz
  obtain ⟨L,hL⟩ := affineClass_eq_iff.mp he.symm
  have ho := hf.border.exact_order (hf.big hr)
  have hp : ExactOrder P (6*r) := by
    rw [←hL,show 6*r=2*r*3 by omega];exact exact_image ho _
  have hc : P.card=3*r+1 := by
    rw [←hL,card_image_of_injective _ L.injective,hf.size_exact];omega
  have hl : (lines P).card+4=2*P.card := by
    rw [hc,←hL,card_lines_affine]
    have := hf.border.count
    omega
  refine ⟨hc,hp,hp.fits.ellipse hp.1,hl,?_,?_,?_⟩
  · intro hx
    have := hp.min (by omega) hx
    omega
  · intro hx
    have hq := centre_map hx L.symm
    rw [←hL,image_affine_symm] at hq
    exact crown_noncentral hr (by decide) (by decide) hz hq
  exact (crown_min hr (by decide) (by decide) hz).move he.symm

theorem triple_iff (hn : 5≤P.card) :
    ExceptionalFour P ↔ ∃ r, 1<r ∧ P.card=3*r+1 ∧ affineClass P=affineClass (tripleArc r) := by
  constructor
  · rintro ⟨he,hm,hf,hc,ha⟩
    rcases low_triple hn he hm hf ha with ⟨-,h⟩|⟨-,h⟩
    · exact (hc h).elim
    exact h
  rintro ⟨r,hr,-,he⟩
  exact (triple_realized hr he).2.2

end Turn.Rim

end Directions
