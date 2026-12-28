module

public import Directions.Reduction.VistaMark

/-!
# Cancelling all affine scale factors in the projective identity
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


def rho (z x : ℂ) := length (x.im-z) x.re

theorem rho_eye (h : x.re ≠ 0) (z : ℂ) : rho z x = ‖(x.re:ℂ)‖ * height (eye z x) := by
  rw [height,← len_mul,mul_one,eye,mul_div_cancel₀ _ (ofReal_ne_zero.mpr h)]
  rfl

theorem rho_pos (h : x.re ≠ 0) (z : ℂ) : 0 < rho z x := by
  rw [rho_eye h z]
  exact mul_pos (norm_pos_iff.mpr (ofReal_ne_zero.mpr h)) (height_pos _)

theorem size_screen (h : x.re ≠ 0) (z t : ℂ) :
    ‖(screen z x).eval t‖ = height t * rho z x * chord t (eye z x) := by
  have he : (screen z x).eval t = (x.re:ℂ) * (eye z x-t) := by
    rw [screen,eval_sub,eval_C,eval_mul,eval_C,eval_X,mul_sub,eye,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr h)]
  have ht := (height_pos t).ne'
  have hq := (height_pos (eye z x)).ne'
  rw [he,norm_mul,norm_sub_rev,chord,rho_eye h]
  field_simp

def rayScale (P : Finset ℂ) := ∏ d ∈ slopeSet P, height d

theorem size_rays (t : ℂ) (P : Finset ℂ) :
    ‖(rays P).eval t‖ = height t ^ (slopeSet P).card * rayScale P *
      (∏ d ∈ slopeSet P, chord t d) := by
  rw [rays_value,norm_prod,rayScale,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro d _
  rw [chord,mul_div_cancel₀ _ (mul_pos (height_pos _) (height_pos _)).ne']

theorem size_all (t z : ℂ) (h : ∀ x ∈ A, x.re ≠ 0) :
    ‖∏ y ∈ A, (screen z y).eval t‖ =
      height t ^ A.card * (∏ y ∈ A, rho z y) * (∏ y ∈ A, chord t (eye z y)) := by
  rw [norm_prod,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun y hy => size_screen (h y hy) _ _

theorem balance {r l D E H B C K : ℝ} (ht : H ≠ 0) (hc : k+2*n = 2*m)
    (he : l*H^k*D*(H^n*B*E)^2 = (H^m*C*K)^2) :
    l*(B*r)^2*D*E^2 = r^2*C^2*K^2 := by
  have h : H^(k+2*n)*(l*D*B^2*E^2) = H^(2*m)*(C^2*K^2) := by
    rw [pow_add,mul_comm 2 n,mul_comm 2 m,pow_mul,pow_mul]
    linear_combination he
  rw [hc] at h
  have hu := mul_left_cancel₀ (pow_ne_zero _ ht) h
  linear_combination r^2 * hu

def markedRoots (P : Finset ℂ) (Q : ℝ[X][X]) (z : ℂ) :=
  projective (radial Q z) (2*deficit P)

def scaleFactor (P : Finset ℂ) (Q : ℝ[X][X]) (z : ℂ) :=
  lead (radial Q z) * (∏ y ∈ P, rho z y)^2 / rayScale P ^ 2

theorem scale_pos (hp : Regular P) (hq : Table P Q)
    (hn : P.Nonempty) (h : ∀ x ∈ P, x.re ≠ 0) (hz : z.im ≠ 0) :
    0 < scaleFactor P Q z := by
  have ha : 0 < rayScale P := prod_pos fun _ _ => height_pos _
  have hb : 0 < ∏ y ∈ P, rho z y := prod_pos fun y hy => rho_pos (h y hy) z
  have hc := lead_pos (nonzero hp hq hn h hz)
  unfold scaleFactor
  positivity

theorem chordal (hp : Regular P) (hq : Table P Q)
    (h : ∀ x ∈ P, x.re ≠ 0) (hx : x ∈ P) (z : ℂ) :
    scaleFactor P Q z * ((markedRoots P Q z).map (distTo (eye z x))).prod *
      (∏ y ∈ P.erase x, chord (eye z x) (eye z y))^2 =
    rho z x ^ 2 * (∏ d ∈ slopeSet P, chord (eye z x) d)^2 := by
  have hn := card_pos.mpr (show P.Nonempty from ⟨_,hx⟩)
  have hh : 2*deficit P + 2*(P.erase x).card = 2*(slopeSet P).card := by
    rw [card_erase_of_mem hx]
    have := Jet.count hp hn
    omega
  have he := congrArg norm (numerator hp hq hx (h _ hx) z)
  rw [norm_mul,norm_pow,norm_pow,sphere (F:=radial Q z) (hq.1.2 (C (-z)) (by simp)),
    size_rays,size_all _ _ (fun y hy => h y (mem_erase.mp hy).2)] at he
  have hs := balance (r:=rho z x) (height_pos _).ne' hh he
  rw [prod_erase_mul _ _ hx] at hs
  have ht : 0 < rayScale P := prod_pos fun _ _ => height_pos _
  rw [scaleFactor,markedRoots,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero _ ht.ne')).mpr
  rw [hs]
  ring

end Vista

end Directions
