module

public import Lift30.Background.Orders.LayerArcNearest

/-!
# A central adjacent pair at the canonical lift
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


theorem strip_eq (g : ℂ) (k h : ℕ) :
    strip g k (roots h)=layers g h k := by
  ext z;rw [Petals.mem_strip,mem_layers]

theorem Stack.charge (o : Stack g h k) (hp : IsPrimitiveRoot u h) :
    (loose (layers g h k) (g^(k-2)*u)).card+
      (loose (layers g h k) (g^(k-1)*u)).card ≤ h+h%2 := by
  have hu : u∈roots h := (mem_roots o.pos).mpr hp.pow_eq_one
  have he := pair_price o.pos o.nonzero o.distinct (Subset.refl (roots h))
    (closed_roots o.pos hu) o.width
  rw [strip_eq,card_roots o.pos] at he
  exact he.trans (Nat.add_le_add_left (fixed_roots o.pos hp) _)

theorem Stack.paired (o : Stack g h k) (ha : (k:ℝ)*angle (g^h)<2*pi)
    (hx : angle g=angle (g^h)/h) (hp : IsPrimitiveRoot u h) :
    Near (products (layers g h k)) (g^(k-1)*u) (g^(k-2)*u) := by
  have hk := o.width
  have hu : u∈roots h := (mem_roots o.pos).mpr hp.pow_eq_one
  have hz := unit_ne (roots_unit o.pos hu)
  have hs : (g^(k-1)*u)^h=(g^h)^(k-1) := by
    rw [mul_pow,hp.pow_eq_one,mul_one,←pow_mul,mul_comm _ h,pow_mul]
  apply o.near ha hs
  · rw [o.labels]
    exact mem_layers.mpr ⟨k-2,by omega,_,hu,rfl⟩
  · intro he
    exact (by omega : k-1≠k-2)
      (coord_inj o.nonzero o.distinct o.pos (by omega) (by omega) hu hu he).1
  rw [mul_div_mul_right _ _ hz,show k-1=k-2+1 by omega,pow_succ,
    show g^(k-2)/(g^(k-2)*g)=g⁻¹ by have := o.nonzero;field_simp,
    angle_inv o.unit,hx]

theorem Stack.candidate (o : Stack g h k) (ha : (k:ℝ)*angle (g^h)<2*pi)
    (hx : angle g=angle (g^h)/h) :
    ∃ j≤h+h%2, Certificate (layers g h k) j := by
  let u := Margin.base h
  have hp : IsPrimitiveRoot u h := base_prim o.pos
  have hn := o.paired ha hx hp
  have hk := o.width
  have hb := o.charge hp
  have hu : u∈roots h := (mem_roots o.pos).mpr hp.pow_eq_one
  refine ⟨_,hb,_,?_,_,?_,hn.1,hn.2,?_⟩
  · rw [o.labels];exact mem_layers.mpr ⟨k-1,by omega,_,hu,rfl⟩
  · rw [o.labels];exact mem_layers.mpr ⟨k-2,by omega,_,hu,rfl⟩
  rw [o.size]
  have := o.cost (g^(k-1)*u)
  have := o.cost (g^(k-2)*u)
  omega

end Turn.Wheel

end Directions
