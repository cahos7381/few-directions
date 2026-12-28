module

public import Directions.Conic.JamisonTests

/-!
# Distance from the pole and absolute stereographic height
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


theorem unit_div (hz : ‖z‖=1) (hs : ‖s‖=1) : ‖z/s‖=1 := by
  rw [norm_div,hz,hs,div_one]

theorem real_lt (hz : ‖z‖=1) (he : z≠1) : z.re<1 := by
  have h₁ := normSq_eq_norm_sq z
  rw [hz,normSq_apply] at h₁
  apply lt_of_le_of_ne ((Complex.re_le_norm z).trans_eq hz)
  intro h
  apply he
  exact Complex.ext (by rwa [one_re]) (by rw [one_im];nlinarith)

theorem diff_pos (hs : ‖s‖=1) (hz : ‖z‖=1) (he : z≠s) :
    0<1-(z/s).re :=
  sub_pos.mpr (real_lt (unit_div hz hs) (by rw [Ne,div_eq_one_iff_eq (unit_ne hs)];exact he))

theorem height_mul (hs : ‖s‖=1) (hz : ‖z‖=1) (he : z≠s) :
    height s z*(1-(z/s).re)= -(z/s).im := by
  rw [height,chart,neg_im,neg_re,←sub_eq_add_neg,div_mul_cancel₀ _ (diff_pos hs hz he).ne']

theorem height_sq (hs : ‖s‖=1) (hz : ‖z‖=1) (he : z≠s) :
    (height s z^2+1)*(1-(z/s).re)=2 := by
  apply mul_right_cancel₀ (diff_pos hs hz he).ne'
  have h := normSq_eq_norm_sq (z/s)
  rw [normSq_apply,unit_div hz hs,one_pow] at h
  rw [mul_assoc,←pow_two,add_mul,←mul_pow,height_mul hs hz he]
  nlinarith

end Turn.Shapes

end Directions
