module

public import Directions.Conic.CompassWindow

/-!
# The two symmetric cores of a paired run
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem double_bands (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hp : p=(n+1)/2) :
    Band (products (doubleArc g n)) (g^(p-1)) g (p-2) ∧
    Band (products (doubleArc g n)) (-(g^(p-1))) g (p-2) := by
  have hu : UnitSet (products (doubleArc g n)) := prod_unit (paired_unit hg)
  have hv : Distinct g (2*(p-2)+1) := fun i hi he => hd.weaken i hi (by omega)
  constructor
  · refine ⟨hu,hg,hv,?_,?_⟩
    · intro i hi
      rw [←pow_add];exact (two_signs hn hg hd (by omega) (by omega)).1
    intro i hi
    rw [←backward_pow hg (by omega)];exact (two_signs hn hg hd (by omega) (by omega)).1
  refine ⟨hu,hg,hv,?_,?_⟩
  · intro i hi
    rw [neg_mul,←pow_add];exact (two_signs hn hg hd (by omega) (by omega)).2
  intro i hi
  rw [neg_mul,←backward_pow hg (by omega)];exact (two_signs hn hg hd (by omega) (by omega)).2

def Both (c g s t : ℂ) :=
  (s=c ∨ s=-c) ∧ (Wing c g 1 t ∨ Wing (-c) g 1 t)

theorem Both.upper (h : Both c g s t) (hc : c≠0) (hr : 0≤g.re) : (t/s).re≤g.re := by
  rcases h with ⟨rfl|rfl,(rfl|rfl)|(rfl|rfl)⟩ <;>
    simp only [pow_one,neg_mul,div_neg_eq_neg_div,neg_div,
      mul_div_cancel_left₀ _ hc,neg_re,conj_re] <;> linarith

end Turn.Shapes

end Directions
