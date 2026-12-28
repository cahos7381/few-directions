module

public import Directions.Reduction.VistaInterpolation

/-!
# Nonreal perspective from a complex translate of a real viewpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}


def eye (z x : ℂ) : ℂ := (x.im - z) / x.re
def screen (z x : ℂ) : ℂ[X] := C (x.im-z) - C (x.re:ℂ)*X
def field (P : Finset ℂ) (z : ℂ) := ∏ x ∈ P, screen z x
def rays (P : Finset ℂ) := (packet (slopeSet P)).map ofRealHom
def radial (Q : ℝ[X][X]) (z : ℂ) := sectionAt Q (C (-z))

theorem eye_im (hz : z.im ≠ 0) (hx : x.re ≠ 0) : (eye z x).im ≠ 0 := by
  rw [eye,div_ofReal_im,sub_im,ofReal_im,zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr hz) hx

theorem row_value (x t : ℂ) : (row x).eval t = x.re*t-x.im := by
  rw [row,eval_map,track,eval₂_sub,eval₂_mul,eval₂_C,eval₂_C,eval₂_X];rfl

theorem eye_value (z : ℂ) (hx : x.re ≠ 0) : (row x).eval (eye z x) = -z := by
  rw [row_value,eye,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hx)]
  ring

theorem screen_value (z x t : ℂ) : (screen z x).eval t = -z - (row x).eval t := by
  rw [row_value,screen,eval_sub,eval_mul,eval_C,eval_C,eval_X]
  ring

theorem screen_zero (z : ℂ) (hx : x.re ≠ 0) : (screen z x).eval (eye z x) = 0 := by
  rw [screen_value,eye_value z hx,sub_self]

theorem disjoint (hxy : x.re ≠ y.re) (ht : t.im ≠ 0) :
    (row x).eval t ≠ (row y).eval t := by
  intro he
  rw [row_value,row_value] at he
  have hi := congrArg Complex.im he
  simp only [sub_im,ofReal_im,mul_im,ofReal_re,zero_mul,add_zero,sub_zero] at hi
  exact hxy (mul_right_cancel₀ ht hi)

theorem eye_inj (hp : Regular P) (hz : z.im ≠ 0) (h : ∀ x ∈ P, x.re ≠ 0) :
    Set.InjOn (eye z) ↑P := by
  intro x hx y hy he
  by_contra hne
  apply disjoint (hp.re_ne hx hy hne) (eye_im hz (h _ hx))
  rw [eye_value z (h _ hx),he,eye_value z (h _ hy)]

theorem rays_value (P : Finset ℂ) (t : ℂ) :
    (rays P).eval t = ∏ d ∈ slopeSet P, (t-d) := by
  rw [rays,packet,Polynomial.map_prod,eval_prod]
  apply prod_congr rfl
  intro d _
  rw [eval_map,eval₂_sub,eval₂_X,eval₂_C]
  rfl

theorem ray_ne (P : Finset ℂ) (ht : t.im ≠ 0) : (rays P).eval t ≠ 0 := by
  rw [rays_value]
  apply prod_ne_zero_iff.mpr
  intro d _
  exact sub_ne_zero.mpr (fun he => ht (by rw [he,ofReal_im]))

end Vista

end Directions
