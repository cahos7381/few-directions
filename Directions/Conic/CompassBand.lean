module

public import Directions.Conic.CompassDistinct

/-!
# Symmetric bands of consecutive powers on the unit circle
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


structure Band (A : Finset ℂ) (c g : ℂ) (k : ℕ) : Prop where
  unit : UnitSet A
  gen : ‖g‖=1
  sep : Distinct g (2*k+1)
  pos : ∀ i, i≤k → c*g^i∈A
  neg : ∀ i, i≤k → c*conj (g^i)∈A

structure Wraps (A : Finset ℂ) (c g : ℂ) (k : ℕ) : Prop extends Band A c g k where
  covers : ∀ z∈A, ∃ i, i≤k ∧ (z=c*g^i ∨ z=c*conj (g^i))

namespace Band
variable (o : Band A c g k)
include o

theorem mid : c∈A := by simpa using o.pos 0 (by omega)

theorem nz : c≠0 := unit_ne (o.unit _ o.mid)

theorem off (hi : 1≤ i) (ht : i≤k) : c*g^i≠c := by
  intro he
  exact o.sep i hi (by omega) (mul_left_cancel₀ o.nz (by rw [he,mul_one]))

theorem dominates (h : Near A c t) (ht : t∈A) (hi : 1≤ i) (hl : i≤k) :
    (g^i).re≤(t/c).re := by
  have hh := h.bound_real o.unit o.mid ht (o.pos i hl) (o.off hi hl) (o.neg i hl)
    (by rw [mul_div_cancel_left₀ _ o.nz,mul_div_cancel_left₀ _ o.nz])
  rwa [mul_div_cancel_left₀ _ o.nz] at hh

theorem high (h : Near A c t) (ht : t∈A) (hr : r≤k)
    (hh : (t/c).re=(g^r).re) : High g k r := by
  intro i hi hl he
  have hu := o.dominates h ht hi hl
  rw [hh] at hu
  exact lt_of_le_of_ne hu (o.sep.cos_ne o.gen he (by omega))

end Band

end Turn.Shapes

end Directions
