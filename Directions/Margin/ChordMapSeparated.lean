module

public import Directions.Margin.ChordMapQuadratic

/-!
# The biquadratic satisfied by a pair of points in two circular layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

def coords (p : ℂ × ℂ) := (p.1 / p.2, p.1 * p.2)

theorem split_distance (F : PlaneMap) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ‖F (a*x) - F (b*y)‖ = r) :
    (2 - (a/b)*(x/y) - ((a/b)*(x/y))⁻¹) *
        (mean F - tilt F * ((a*b)*(x*y)) - conj (tilt F) / ((a*b)*(x*y))) =
      (↑(r^2) : ℂ) := by
  have ht := chord_factor F (show ‖a*x‖ = 1 by simp [ha,hx])
    (show ‖b*y‖ = 1 by simp [hb,hy])
  rw [he] at ht
  rw [ht,div_mul_div_comm,inv_div,mul_mul_mul_comm a b x y]

theorem clear_equation {C T U D : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : (2 - a*x - (a*x)⁻¹) * (C - T*(b*y) - U/(b*y)) = D) :
    (-a*x^2+2*x+ -a⁻¹) * (-(T*b)*y^2+C*y+ -(U/b)) = D*x*y := by
  rw [← he]
  field_simp
  ring

theorem eq_coords (F : PlaneMap) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ‖F (a*x) - F (b*y)‖ = r) :
    (-(a/b)*(coords (x,y)).1^2+2*(coords (x,y)).1+ -(a/b)⁻¹) *
      (-(tilt F*(a*b))*(coords (x,y)).2^2+mean F*(coords (x,y)).2+
        -(conj (tilt F)/(a*b))) = (↑(r^2) : ℂ)*(coords (x,y)).1*(coords (x,y)).2 :=
  clear_equation (div_ne_zero (unit_ne ha) (unit_ne hb))
    (mul_ne_zero (unit_ne ha) (unit_ne hb))
    (div_ne_zero (unit_ne hx) (unit_ne hy)) (mul_ne_zero (unit_ne hx) (unit_ne hy))
    (split_distance F ha hb hx hy he)

end Chord

end Directions
