module

public import Directions.Conic.CompassMirror

/-!
# Stereographic order on either side of a symmetric chord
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


theorem axis_height (hc : ‖c‖=1) (hu : ‖u‖=1) (hz : ‖z‖=1) (hne : z≠c*u) :
    (u.im*height (c*u) z-u.re)*(1-(z/(c*u)).re)=(z/c).re-u.re := by
  have hs : ‖c*u‖=1 := by rw [norm_mul,hc,hu,one_mul]
  have hx := unit_ne hu
  have hh : z/c=z/(c*u)*u := by field_simp
  rw [sub_mul,mul_assoc,height_mul hs hz hne,hh,mul_re]
  ring

theorem axis_sym (hc : ‖c‖=1) (hu : ‖u‖=1) (hn : u≠conj u) :
    u.im*height (c*u) (c*conj u)=u.re := by
  have hz : ‖c*conj u‖=1 := by rw [norm_mul,hc,norm_conj,hu,mul_one]
  have hs : ‖c*u‖=1 := by rw [norm_mul,hc,hu,mul_one]
  have he : c*conj u≠c*u := fun e => hn (mul_left_cancel₀ (unit_ne hc) e.symm)
  have h := axis_height hc hu hz he
  rw [mul_div_cancel_left₀ _ (unit_ne hc),conj_re,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (diff_pos hs hz he).ne')

theorem axis_test (hc : ‖c‖=1) (hu : ‖u‖=1) (hn : u≠conj u) (hz : ‖z‖=1)
    (he : z≠c*u) :
    u.re<(z/c).re ↔ u.im*height (c*u) (c*conj u)<u.im*height (c*u) z := by
  have hs : ‖c*u‖=1 := by rw [norm_mul,hc,hu,mul_one]
  rw [axis_sym hc hu hn,←sub_pos,←axis_height hc hu hz he,
    mul_pos_iff_of_pos_right (diff_pos hs hz he),sub_pos]

end Turn.Shapes

end Directions
