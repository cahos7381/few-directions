module

public import Lift30.Background.Structure.BorderPathStaggered

/-!
# Affine forms and the exact obstruction to a smaller polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}

/-- Two equally long runs, with the antipodal run displaced by one. -/
def Shifted (P : Finset ℂ) : Prop :=
  ∃ (L : PlaneMap) (g : ℂ) (q : ℕ), P.card=2*q ∧ ‖g‖=1 ∧
    Distinct (g^2) (2*q) ∧ P.image L=staggered g q

/-- A progression of n+1 points with the second point removed. -/
def Missing (P : Finset ℂ) : Prop :=
  ∃ (L : PlaneMap) (w : ℂ) (q : ℕ), P.card=2*q+1 ∧ ‖w‖=1 ∧
    Distinct w (4*q+1) ∧ P.image L=punctured w q

theorem deduce_form (hP : Regular P) (he : OnEllipse P) (hn : 6≤P.card)
    (hm : (lines P).card+2=2*P.card) (hv : vacancies P i=2)
    (hno : ¬FitsOrder P (lines P).card) : Shifted P ∨ Missing P := by
  obtain ⟨F,g,c,o⟩ := extract_ribbon hP he (by omega) hm hv hno
  by_cases h : P.card%2=0
  · rw [show (P.card+1)/2=P.card/2 by omega] at o
    obtain ⟨L,ha⟩ := o.even_form (by omega)
    refine .inl ⟨L,g,P.card/2,by omega,o.gen,?_,ha⟩
    intro j hj hh h'
    exact no_small hm hno (by omega : 0<2*j) (by omega)
      ((staggered_order (by omega) (by omega) o.gen ha (by omega)).mpr ⟨j,rfl,h'⟩)
  rw [show (P.card+1)/2=P.card/2+1 by omega] at o
  obtain ⟨L,w,hw,ha⟩ := o.odd_form (by omega)
  refine .inr ⟨L,w,P.card/2,by omega,hw,?_,ha⟩
  intro j hj hh h'
  exact no_small hm hno hj (by omega)
    ((punctured_order (by omega) (by omega) hw ha hj).mpr h')

theorem Shifted.total (o : Shifted P) (hn : 6≤P.card) :
    (lines P).card+2=2*P.card ∧ ¬FitsOrder P (lines P).card := by
  obtain ⟨L,g,q,he,hg,hd,ha⟩ := o
  have hh := staggered_total hg (by omega) hd
  rw [←ha,prod_card,card_codes_affine,←card_lines] at hh
  refine ⟨by omega,fun h => ?_⟩
  obtain ⟨j,hj,hw⟩ := (staggered_order (by omega) (by omega) hg ha (by omega)).mp h
  exact hd _ (by omega) (by omega) hw

theorem Missing.total (o : Missing P) (hn : 6≤P.card) :
    (lines P).card+2=2*P.card ∧ ¬FitsOrder P (lines P).card := by
  obtain ⟨L,w,q,he,hw,hd,ha⟩ := o
  have hh := missing_total hw (by omega) hd
  rw [←ha,prod_card,card_codes_affine,←card_lines] at hh
  refine ⟨by omega,fun h => hd _ (by omega) (by omega)
    ((punctured_order (by omega) (by omega) hw ha (by omega)).mp h)⟩

end Turn.Margin

end Directions
