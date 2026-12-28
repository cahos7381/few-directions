module

public import Directions.Reduction.VistaPencil

/-!
# The squared interpolation identity on a perspective pencil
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


theorem gap_product (P : Finset ℂ) (x t : ℂ) :
    (gaps P x).eval₂ ofRealHom t =
       ∏ y ∈ P.erase x, ((row x).eval t - (row y).eval t) := by
  rw [← eval_map,gaps,Polynomial.map_prod,eval_prod]
  exact prod_congr rfl fun _ _ => by rw [Polynomial.map_sub,eval_sub];rfl

theorem screen_derivative (z x : ℂ) :
    derivative (screen z x) = C (-(x.re:ℂ)) := by
  simp [screen,derivative_sub]

theorem value_derivative (hx : x ∈ P) (h : x.re ≠ 0) (z : ℂ) :
    (derivative (field P z)).eval (eye z x) =
       (-(x.re:ℂ)) * (gaps P x).eval₂ ofRealHom (eye z x) := by
  rw [field,← prod_erase_mul P _ hx,derivative_mul,eval_add,eval_mul,eval_mul,screen_zero z h,
    mul_zero,zero_add,screen_derivative,eval_C,eval_prod,gap_product,mul_comm]
  simp_rw [screen_value,eye_value z h]

theorem evaluation (hp : Regular P) (hq : Table P Q) (hx : x ∈ P) (h : x.re ≠ 0) (z : ℂ) :
    (radial Q z).eval (eye z x) * ((derivative (field P z)).eval (eye z x))^2 =
      (x.re:ℂ)^2 * ((rays P).eval (eye z x))^2 := by
  have ht : (C (-z)).eval (eye z x) = (row x).eval (eye z x) := by
    rw [eval_C,eye_value z h]
  rw [radial,cross ht,hq.2 x hx,eval₂_pow,value_derivative hx h z,rays,eval_map,
    ← fundamental hp hx,eval₂_mul]
  ring

theorem radial_nonzero (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (h : x.re ≠ 0) (hz : z.im ≠ 0) :
    (radial Q z).eval (eye z x) ≠ 0 ∧
      (derivative (field P z)).eval (eye z x) ≠ 0 := by
  have hn : (x.re:ℂ) ≠ 0 := ofReal_ne_zero.mpr h
  have he := evaluation hp hq hx h z
  have hn' := mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 (ray_ne P (eye_im hz h)))
  rw [← he] at hn'
  exact ⟨left_ne_zero_of_mul hn',fun he => hn' (by rw [he];ring)⟩

theorem quotient (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (h : x.re ≠ 0) (hz : z.im ≠ 0) :
    (radial Q z).eval (eye z x) = (x.re:ℂ)^2 * ((rays P).eval (eye z x))^2 /
      ((derivative (field P z)).eval (eye z x))^2 :=
  (eq_div_iff (pow_ne_zero _ (radial_nonzero hp hq hx h hz).2)).mpr (evaluation hp hq hx h z)

theorem degree (hp : Regular P) (hq : Table P Q) (z : ℂ) :
    (radial Q z).natDegree ≤ 2 * ((lines P).card - (P.card-1)) := by
  have h := hq.1.2 (C (-z)) (by simp)
  rwa [deficit,Turn.slope_count hp] at h

theorem nonzero (hp : Regular P) (hq : Table P Q)
    (hn : P.Nonempty) (h : ∀ x ∈ P, x.re ≠ 0) (hz : z.im ≠ 0) :
    radial Q z ≠ 0 := by
  obtain ⟨x,hx⟩ := hn
  intro he
  exact (radial_nonzero hp hq hx (h x hx) hz).1 (by rw [he];simp)

theorem numerator (hp : Regular P) (hq : Table P Q) (hx : x ∈ P)
    (h : x.re ≠ 0) (z : ℂ) :
    (radial Q z).eval (eye z x) *
        (∏ y ∈ P.erase x, (screen z y).eval (eye z x))^2 =
      ((rays P).eval (eye z x))^2 := by
  have he := evaluation hp hq hx h z
  rw [value_derivative hx h z,gap_product,eye_value z h,mul_pow,neg_sq,mul_left_comm] at he
  simp_rw [screen_value]
  exact mul_left_cancel₀ (pow_ne_zero _ (ofReal_ne_zero.mpr h)) he

end Vista

end Directions
