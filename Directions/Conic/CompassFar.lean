module

public import Directions.Conic.CompassAxis

/-!
# Symmetric chord endpoints must be on the far supporting line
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


theorem agree_sign {d a b e : ℝ} (h₁ : 0<d*a) (h₂ : 0<e*a) (h₃ : 0<d*b) : 0<e*b := by
  have h : 0<d*a*(e*b) := by rw [show d*a*(e*b)=e*a*(d*b) by ring];exact mul_pos h₂ h₃
  exact pos_of_mul_pos_right h h₁.le

theorem symmetric_near (ha : UnitSet A) (hc : c∈A) (hu : ‖u‖=1) (hn : u≠conj u) :
    Near A (c*u) (c*conj u) ↔ ∀ z∈A, z≠c*u → z≠c*conj u → u.re<(z/c).re := by
  have h := ha _ hc
  have hz := unit_ne h
  have ho : u≠1 := fun e => hn (by rw [e,map_one])
  have h₁ : c≠c*u := fun e => ho (mul_left_cancel₀ hz (show c*u=c*1 by rw [mul_one,e.symm]))
  have h₂ : c≠c*conj u := by
    intro he
    have ht : conj u=1 := mul_left_cancel₀ hz (by rw [←he,mul_one])
    exact ho ((map_eq_one_iff _ (starRingEnd ℂ).injective).mp ht)
  constructor
  · rintro ⟨-,d,-,hh⟩ z hZ h₃ h₄
    have h₅ := sub_pos.mpr (hh _ hc h₁ h₂)
    have h₆ := sub_pos.mpr ((axis_test h hu hn h h₁).mp
      (by rw [div_self hz,one_re];exact real_lt hu ho))
    have h₇ := sub_pos.mpr (hh _ hZ h₃ h₄)
    rw [←mul_sub] at h₅ h₆ h₇
    rw [axis_test h hu hn (ha _ hZ) h₃,←sub_pos,←mul_sub]
    exact agree_sign h₅ h₆ h₇
  intro hh
  refine ⟨fun e => hn (mul_left_cancel₀ hz e),u.im,?_,fun z hZ h₃ h₄ =>
    (axis_test h hu hn (ha _ hZ) h₃).mp (hh _ hZ h₃ h₄)⟩
  intro h₀
  exact hn (Complex.ext (by rw [conj_re]) (by rw [conj_im,h₀,neg_zero]))

end Turn.Shapes

end Directions
