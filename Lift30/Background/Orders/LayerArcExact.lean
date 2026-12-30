module

public import Lift30.Background.Orders.LayerArcPair

/-!
# An exact angular test for attaining fewer than two layers of vacancies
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


theorem layers_congr (hh : 0<h) (hg : g≠0) (hw : w≠0) (he : g^h=w^h) (k : ℕ) :
    layers g h k=layers w h k := by
  ext x;rw [layer_index hh hg,layer_index hh hw,he]

theorem Stack.lifted (o : Stack g h k) :
    Stack (liftAngle (g^h) h) h k :=
  ⟨lift_norm ..,by rw [lift_power o.norm o.pos];exact o.distinct,o.width,o.depth⟩

theorem Stack.cert (o : Stack g h k) (ha : (k:ℝ)*angle (g^h)<2*pi) :
    Certificate (layers g h k) (h+h%2) := by
  have hp := lift_power o.norm o.pos
  obtain ⟨j,hj,hc⟩ := o.lifted.candidate (by rwa [hp]) (by rw [hp,lift_phase o.pos])
  rw [layers_congr o.pos o.lifted.nonzero o.nonzero hp] at hc
  have := o.depth
  have := Nat.mul_le_mul_right h o.width
  have hs : j<(layers g h k).card := by rw [o.size];omega
  have hb := (o.short (by omega : j<2*h) ((attainable_iff o.model.unit hs).mpr hc)).1
  exact le_antisymm hj hb ▸ hc

theorem Stack.low (o : Stack g h k) :
    (∃ j<2*h, Attained (layers g h k) j) ↔ (k:ℝ)*angle (g^h)<2*pi := by
  refine ⟨fun ⟨_,hj,ha⟩ => (o.short hj ha).2,fun ha => ?_⟩
  have := o.depth
  have := Nat.mul_le_mul_right h o.width
  exact ⟨h+h%2,by omega,(attainable_iff o.model.unit
    (by rw [o.size];omega)).mpr (o.cert ha)⟩

theorem Stack.minimum (o : Stack g h k) :
    IsLeast {j | Attained (layers g h k) j} (h+h%2) ↔ (k:ℝ)*angle (g^h)<2*pi := by
  have := o.depth
  have := Nat.mul_le_mul_right h o.width
  refine ⟨fun ha => o.low.mp ⟨_,by omega,ha.1⟩,fun ha => ⟨?_,?_⟩⟩
  · exact (attainable_iff o.model.unit (by rw [o.size];omega)).mpr (o.cert ha)
  intro j hj
  by_cases hl : j<2*h
  · exact (o.short hl hj).1
  omega

end Turn.Wheel

end Directions
