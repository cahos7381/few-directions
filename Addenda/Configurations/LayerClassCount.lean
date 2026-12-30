module

public import Lift30.Background.Orders.LayerClassMotion

/-!
# Counting rotations and reflections, including the two-layer case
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


theorem Stack.aut_card (o : Stack g h k) : (motions g h k).card=2*h := by
  let A := roots h
  have hu (x) (hx : x∈A) := unit_ne (roots_unit o.pos hx)
  have hg := pow_ne_zero (k-1) o.nonzero
  have ha : Set.InjOn Symmetry.rotation ↑A := by
    intro x hx y hy h
    simpa only [Symmetry.rotation_apply (hu _ hx),Symmetry.rotation_apply (hu _ hy),
      mul_one] using congrArg (fun L : PlaneMap => L 1) h
  have hb : Set.InjOn (fun z => Symmetry.reflection (z*g^(k-1))) ↑A := by
    intro x hx y hy h
    apply mul_right_cancel₀ hg
    simpa only [Symmetry.reflection_apply (mul_ne_zero (hu _ hx) hg),
      Symmetry.reflection_apply (mul_ne_zero (hu _ hy) hg),map_one,mul_one] using
        congrArg (fun L : PlaneMap => L 1) h
  rw [motions,card_union_of_disjoint,card_image_of_injOn ha,card_image_of_injOn hb]
  · unfold A;rw [card_roots o.pos,two_mul]
  apply disjoint_left.mpr
  intro F hx hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',he⟩ := mem_image.mp hy
  exact distinct_motion (hu x hx') (mul_ne_zero (hu y hy') hg) he.symm

theorem Stack.symmetries (o : Stack g h k) (he : P.image F=layers g h k) :
    (automorphisms P).ncard=2*h := by
  rw [transport_count F,he,o.actions,Set.ncard_coe_finset,o.aut_card]

end Turn.Wheel

end Directions
