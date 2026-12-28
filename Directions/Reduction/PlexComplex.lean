module

public import Directions.Reduction.JamisonBarycenter

/-!
# Complex fibers of the bivariate table
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Plex

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A T : Finset ℂ} {x y z p q a b t v : ℂ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℂ[X]} {Q R : ℝ[X][X]}

def project (t x : ℂ) : ℂ := (x.re:ℂ)*t - x.im
def plug (t : ℂ) := eval₂RingHom ofRealHom t
def fiber (t : ℂ) (Q : ℝ[X][X]) := Q.map (plug t)
def gapsAt (S : Finset ℂ) (t z : ℂ) := ∏ y ∈ S, (z - project t y)
def jac (S : Finset ℂ) (t x : ℂ) := gapsAt (S.erase x) t (project t x)
def numerator (P : Finset ℂ) (t : ℂ) := (Vista.rays P).eval t ^ 2

theorem track_at (x t : ℂ) : plug t (track x) = project t x := by
  change (track x).eval₂ ofRealHom t = _
  rw [← eval_map]
  exact Vista.row_value x t

theorem injective (ht : t.im ≠ 0) : Function.Injective (project t) := by
  intro x y h
  have h₁ := congrArg Complex.im h
  have h₂ := congrArg Complex.re h
  simp only [project,sub_im,mul_im,ofReal_im,sub_zero,sub_re,mul_re,zero_mul,add_zero,
    ofReal_re] at h₁ h₂
  have he := mul_right_cancel₀ ht h₁
  rw [he] at h₂
  exact Complex.ext he (by linarith only [h₂])

theorem jac_ne (ht : t.im ≠ 0) (S : Finset ℂ) (x : ℂ) : jac S t x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro y hy
  exact sub_ne_zero.mpr (fun e => (mem_erase.mp hy).1 ((injective ht e).symm))

theorem gaps_at (P : Finset ℂ) (x t : ℂ) :
    plug t (gaps P x) = jac P t x := by
  simp only [gaps,map_prod,map_sub,track_at,jac,gapsAt]

theorem weight_at (hp : Regular P) (hx : x ∈ P) (ht : t.im ≠ 0) :
    plug t (Jet.weight P x) = (Vista.rays P).eval t / jac P t x := by
  apply (eq_div_iff (jac_ne ht P x)).mpr
  rw [← gaps_at,← map_mul,fundamental hp hx,Vista.rays,eval_map]
  rfl

theorem fiber_at (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (ht : t.im ≠ 0) :
    (fiber t Q).eval (project t x) = Plex.numerator P t / (jac P t x)^2 := by
  rw [fiber,← track_at,eval_map_apply,hq.2 _ hx,map_pow,weight_at hp hx ht,div_pow]
  rfl

theorem nonzero (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (ht : t.im ≠ 0) :
    (fiber t Q).eval (project t x) ≠ 0 := by
  rw [fiber_at hp hq hx ht]
  exact div_ne_zero (pow_ne_zero _ (ray_ne P ht)) (pow_ne_zero _ (jac_ne ht P x))

theorem width (hq : Table P Q) (t : ℂ) :
    (fiber t Q).natDegree ≤ 2 * deficit P := natDegree_map_le.trans hq.1.1

end Plex

end Directions
