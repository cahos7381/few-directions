module

public import Addenda.Configurations.LayerClassOrder

/-!
# Reduced positive numerators classifying the angular window
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals

open Turn.Neck


def indices (k r : ℕ) := (range r).filter (fun i => 0< i ∧ i.Coprime r ∧ k*i<r)

theorem index_mem (hk : 2≤k) :
    i∈indices k r ↔ 0< i ∧ i.Coprime r ∧ k*i<r := by
  rw [indices,mem_filter,mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  have := Nat.mul_le_mul_right i hk
  omega

theorem test_angle (hr : 0<r) (hi : 2*i≤r) :
    (k:ℝ)*angle (Margin.base r^i)<2*pi ↔ k*i<r := by
  rw [base_angle hr hi,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  have he : (k:ℝ)*(2*i*pi)<2*pi*r ↔ (k:ℝ)*i<r := by
    rw [show (k:ℝ)*(2*i*pi)=2*pi*(k*i) by ring,mul_lt_mul_iff_right₀ (by positivity)]
  rw [he]
  exact_mod_cast Iff.rfl

theorem Stack.index (o : Stack g h k) (ha : (k:ℝ)*angle (g^h)<2*pi)
    (hp : IsPrimitiveRoot (g^h) r) (hr : 0<r) :
    ∃ i∈indices k r, g^h=Margin.base r^i ∨ g^h=(Margin.base r^i)⁻¹ := by
  have hk := o.width
  obtain ⟨i,hi,hl,he⟩ := half_index hr hp.pow_eq_one (o.distinct 2 (by decide) (by omega))
  have hx : IsPrimitiveRoot (Margin.base r^i) r := by
    rcases he with h|h
    · rw [←h];exact hp
    rw [h] at hp
    simpa using hp.inv
  have ht := ((base_prim hr).pow_iff_coprime hr i).mp hx
  refine ⟨i,(index_mem hk).mpr ⟨hi,ht,(test_angle hr hl.le).mp ?_⟩,he⟩
  rcases he with h|h
  · rwa [←h]
  rwa [h,angle_inv (base_unit hr _)] at ha

def polygonStack (h k r i : ℕ) := layers (liftAngle (Margin.base r^i) h) h k

def smallClasses (h k r : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P, P.card=k*h ∧ LayerType P h ∧ ExactOrder P (h*r) ∧ affineClass P=C}

end Turn.Wheel

end Directions
