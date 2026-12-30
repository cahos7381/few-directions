module

public import Addenda.Configurations.LayerClassCount

/-!
# The exact order is h times the order of the projected rotation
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


theorem Stack.fit (o : Stack g h k) (he : P.image F=layers g h k) (hr : 0<r) :
    FitsOrder P (h*r) ↔ (g^h)^r=1 := by
  have hn : 5≤P.card := by
    have := o.big
    rwa [←he,card_image_of_injective _ F.injective] at this
  rw [layers_order hn o.pos o.width o.unit he (Nat.mul_pos o.pos hr),
    ←pow_mul,and_iff_right (dvd_mul_right h r)]

theorem Stack.primitive (o : Stack g h k) (he : P.image F=layers g h k) (hr : 0<r) :
    ExactOrder P (h*r) ↔ IsPrimitiveRoot (g^h) r := by
  constructor
  · intro ht
    refine ⟨(o.fit he hr).mp ht.fits,fun l hl => ?_⟩
    by_cases hh : l=0
    · rw [hh];exact dvd_zero _
    exact (Nat.mul_dvd_mul_iff_left o.pos).mp ((ht.2 _ (Nat.mul_pos o.pos (by omega : 0<l))).mp
      ((o.fit he (by omega : 0<l)).mpr hl))
  intro hd
  have hn : 5≤P.card := by
    have := o.big
    rwa [←he,card_image_of_injective _ F.injective] at this
  refine ⟨Nat.mul_pos o.pos hr,fun j hj => ⟨?_,?_⟩⟩
  · intro hl
    obtain ⟨l,rfl⟩ := ((layers_order hn o.pos o.width o.unit he hj).mp hl).1
    have hl' := Nat.pos_of_mul_pos_left hj
    exact (Nat.mul_dvd_mul_iff_left o.pos).mpr
      (hd.dvd_of_pow_eq_one l ((o.fit he hl').mp hl))
  exact ((o.fit he hr).mpr hd.pow_eq_one).more (Nat.mul_pos o.pos hr) hj

theorem Stack.order (o : Stack g h k) (he : P.image F=layers g h k) :
    ExactOrder P N ↔ ∃ r, 2*k≤r ∧ N=h*r ∧ IsPrimitiveRoot (g^h) r := by
  have hk := o.width
  constructor
  · intro ho
    have hn : 5≤P.card := by
      have := o.big
      rwa [←he,card_image_of_injective _ F.injective] at this
    obtain ⟨r,rfl⟩ := ((layers_order hn o.pos hk o.unit he ho.1).mp ho.fits).1
    have hp := Nat.pos_of_mul_pos_left ho.1
    have hr := (o.primitive he hp).mp ho
    exact ⟨r,le_of_not_gt (fun hh => o.distinct r hp hh hr.pow_eq_one),rfl,hr⟩
  rintro ⟨r,hr,rfl,hd⟩
  exact (o.primitive he (by omega)).mpr hd

end Turn.Wheel

end Directions
