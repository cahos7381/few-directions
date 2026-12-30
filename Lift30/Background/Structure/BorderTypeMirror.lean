module

public import Lift30.Background.Structure.BorderTypeLift

/-!
# The unique nonidentity symmetry exchanges the two exceptional endpoints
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
open Real (pi)


theorem staggered_reverse (hg : ‖g‖=1) (hq : 1≤q) :
    (staggered g q).image (Symmetry.reflection (-(g^q)))=staggered g q := by
  have hz := unit_ne hg
  have hh : ‖g^q‖=1 := by rw [norm_pow,hg,one_pow]
  apply fixes_of_into
  intro x hx
  rw [Symmetry.reflection_apply (neg_ne_zero.mpr (pow_ne_zero _ hz)),staggered_mem hq]
  rcases (staggered_mem hq).mp hx with rfl|rfl|⟨i,hi,hl,he⟩
  · exact .inr (.inl (by rw [map_one,mul_one]))
  · exact .inl (by rw [map_neg,neg_mul_neg,unit_conj hh])
  exact .inr (.inr ⟨q-i,by omega,by omega,by
    rw [mul_pow,neg_sq,swap_square,←map_pow (starRingEnd ℂ),←he,
      ←backward_pow (by rw [norm_pow,hg,one_pow]) (by omega)]⟩)

theorem staggered_motion (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    (staggered g q).image F=staggered g q ↔
      F=AffineEquiv.refl _ _ ∨ F=Symmetry.reflection (-(g^q)) := by
  constructor
  · intro h
    exact (staggered_pins hg hg hq hd rfl h).2
  rintro (rfl|rfl)
  · exact image_id
  exact staggered_reverse hg (by omega)

theorem staggered_nontrivial (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    Symmetry.reflection (-(g^q))≠AffineEquiv.refl ℝ ℂ := by
  intro he
  have hh := congrArg (fun G : PlaneMap => G 1) he
  change Symmetry.reflection (-(g^q)) 1=1 at hh
  rw [Symmetry.reflection_apply (neg_ne_zero.mpr (pow_ne_zero _ (unit_ne hg))),map_one,mul_one] at hh
  exact hd _ (by omega : 0<q) (by omega) (by rw [←swap_square,←neg_sq,hh,one_pow])

end Turn.Margin

end Directions
