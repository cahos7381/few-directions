module

public import Lift30.Background.Orders.LayerClassTurn
public import Lift30.Background.Results.JamisonLayerArc

/-!
# The projected step up to inversion is a complete affine invariant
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


theorem Stack.scaled (o : Stack g h k) (p : Stack w h k) (hz : z≠0)
    (he : shift z (layers g h k)=layers w h k) :
    g^h=w^h ∨ g^h=(w^h)⁻¹ :=
  projected_step o.width p.distinct (pow_ne_zero _ p.nonzero) o.distinct
    (pow_ne_zero _ hz) (pow_ne_zero _ o.nonzero) (o.projects p he)

theorem Stack.equiv (o : Stack g h k) (p : Stack w h k) :
    affineClass (layers g h k)=affineClass (layers w h k) ↔ g^h=w^h ∨ g^h=(w^h)⁻¹ := by
  rw [affine_iff o.model.unit p.model.unit o.big]
  constructor
  · rintro ⟨z,hz,he|he⟩
    · exact o.scaled p hz he
    rw [o.flip] at he
    have ha := o.inverse.scaled p hz he
    rw [inv_pow,inv_eq_iff_eq_inv,inv_inj] at ha
    exact ha.symm
  rintro (h|h)
  · exact ⟨1,one_ne_zero,.inl (by rw [shift_one,layers_congr o.pos o.nonzero p.nonzero h])⟩
  refine ⟨1,one_ne_zero,.inr ?_⟩
  rw [shift_one,o.flip]
  apply layers_congr o.pos o.inverse.nonzero p.nonzero
  rw [inv_pow,h,inv_inv]

theorem Stack.phase_eq (o : Stack g h k) (p : Stack w h k) :
    affineClass (layers g h k)=affineClass (layers w h k) ↔ angle (g^h)=angle (w^h) := by
  rw [o.equiv p,←cos_iff o.norm p.norm]
  exact ⟨fun h => by rw [angle_cos o.norm,angle_cos p.norm,h],
    fun h => by rw [←cos_angle o.norm,←cos_angle p.norm,h]⟩

theorem Stack.rotation (o : Stack g h k) :
    shift z (layers g h k)=layers g h k ↔ z∈roots h := by
  rw [mem_roots o.pos]
  refine ⟨fun he => arc_rigid o.width o.distinct (pow_ne_zero _ o.nonzero) (o.projects o he),?_⟩
  intro hz
  have hn := unit_ne (roots_unit o.pos ((mem_roots o.pos).mpr hz))
  apply eq_of_subset_of_card_le _ (shift_size hn _).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
  rwa [layer_index o.pos o.nonzero,mul_pow,hz,one_mul,←layer_index o.pos o.nonzero]

end Turn.Wheel

end Directions
