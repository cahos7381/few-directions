module

public import Directions.Margin.Mantle27TorusUniversal36

/-!
# The common coefficient controls simultaneous sign changes
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

def Joint (Q : Quad) (S : Finset (ℂ × ℂ)) : Prop :=
  ∃ p ∈ S, Q.Holds (-p.1) (-p.2)

def Aligned (Q : Quad) (h : ℕ) (v : ℂ) : Prop :=
  (Q.f/Q.d)^(2*h) = (v^2)^(2*h)

theorem joint_constant (hy : y ≠ 0)
    (he : Q.Holds x y) (hg : Q.Holds (-x) (-y)) :
    P x*P (-x)*Q.e = -2 := by
  have hl : Q.poly.eval y-Q.poly.eval (-y)=2*Q.e*y := by rw [Q.poly_eval,Q.poly_eval];ring
  have hu : P x+P (-x) = -4 := by simp only [P,inv_neg];ring
  apply mul_right_cancel₀ hy
  unfold Holds at he hg
  linear_combination P (-x)*he/2-P x*hg/2-P x*P (-x)*hl/2+y*hu/2

theorem joint_values (hx : x ≠ 0) (hz : z ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (he : Q.Holds x y) (hg : Q.Holds (-x) (-y))
    (hf : Q.Holds z t) (hi : Q.Holds (-z) (-t)) :
    x^2=z^2 ∨ x^2=(z⁻¹)^2 := by
  have h := joint_constant hy he hg
  have h' := joint_constant ht hf hi
  have hn := right_ne_zero_of_mul (h.trans_ne (by norm_num))
  have h₁ := mul_right_cancel₀ hn (h.trans h'.symm)
  have h₂ : (x^2-z^2)*(x^2*z^2-1)=0 := by
    unfold P at h₁
    field_simp at h₁
    linear_combination -h₁
  rcases mul_eq_zero.mp h₂ with a|a
  · exact .inl (sub_eq_zero.mp a)
  exact .inr (by rw [inv_pow];exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp a))

theorem y_product (hy : y ≠ 0) (hn : y ≠ t) (he : Q.Holds x y) (hf : Q.Holds x t) :
    Q.f/Q.d = y*t := by
  have hp := left_ne_zero_of_mul (show P x * Q.poly.eval y ≠ 0 from he.trans_ne hy)
  rw [div_eq_iff Q.hd]
  apply mul_left_cancel₀ (mul_ne_zero hp (sub_ne_zero.mpr hn))
  unfold Holds at he hf
  rw [poly_eval] at he hf
  linear_combination y*hf - t*he

end Dyadic.Quad

end Directions.Biquad
