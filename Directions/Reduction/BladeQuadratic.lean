module

public import Directions.Reduction.BladeRows

/-!
# An explicit nonzero conic from two evaluations of the signed factors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Blade

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b : ℂ} {t c d u v : ℝ} {n m k : ℕ}
  {W : ℂ → ℝ[X]}


def equation (U V B c k X Y : ℝ) :=
  4 * (V*X - U*Y) * (V*X - U*Y + B*(U+c*X)) = k * B^2 * X^2

theorem eliminate {U V B X Y l r K : ℝ}
    (h : 2*(U+c*X) = l*X - r*X)
    (h' : 2*(V+c*Y) = l*Y - r*(Y-B)) (hk : l*r=K) : equation U V B c K X Y := by
  have hr : 2*(V*X-U*Y) = r * B * X := by
    linear_combination X * h' - Y * h
  have hl : 2*(V*X-U*Y+B*(U+c*X)) = l * B * X := by
    linear_combination X * h' + (B-Y)*h
  unfold equation
  rw [← hk]
  calc
    _ = (2*(V*X-U*Y))*(2*(V*X-U*Y+B*(U+c*X))) := by ring
    _ = _ := by rw [hr,hl];ring

def rel (a x : ℂ) (t : ℝ) := (track x).eval t - (track a).eval t

theorem relative (h : a.re ≠ b.re) : rel a b (slope a b) = 0 := by
  unfold rel
  exact sub_eq_zero.mpr ((collision h).mpr rfl).symm

theorem offset {K : ℝ} (hf : All P W a b c K) (hx : x ∈ P)
    (hv : rel a b t = 0) (d : ℝ) : equation ((W a).eval t) ((W a).eval d)
      (rel a b d) c K (rel a x t) (rel a x d) := by
  by_cases hxa : x = a
  · subst x;simp [rel,equation]
  by_cases hxb : x = b
  · subst x;rw [hv];unfold equation;ring
  obtain ⟨l,r,hl,hr,hk⟩ := hf x hx hxa hxb
  have h (s : ℝ) : 2*((W a).eval s+c*rel a x s) =
      l*rel a x s - r*(rel a x s - rel a b s) := by
    have hi := congrArg (Polynomial.eval s) hl
    have hj := congrArg (Polynomial.eval s) hr
    simp only [beam,eval_sub,eval_add,eval_mul,eval_C] at hi hj
    unfold rel
    linear_combination hi - hj
  exact eliminate (by simpa only [hv,sub_zero] using h t) (h d) hk

def frame (a : ℂ) (t : ℝ) :=
  changeAxes t (-1) (t+1) (-1) (a.im-a.re*t) (a.im-a.re*(t+1)) (by ring_nf;norm_num)

theorem coordinates (a x : ℂ) (t : ℝ) :
    (frame a t x).re = rel a x t ∧ (frame a t x).im = rel a x (t+1) := by
  simp only [frame,changeAxes_re,changeAxes_im,rel,projection]
  constructor <;> ring

theorem conic_of_eq {U V B K : ℝ} (hu : U ≠ 0)
    (he : ∀ x ∈ P, equation U V B c K (rel a x t) (rel a x (t+1))) :
    OnConic P := by
  apply OnConic.pull (F := frame a t)
  refine ⟨4*V^2+4*B*c*V-K*B^2,-8*V*U-4*B*c*U,4*U^2,4*B*U*V,-4*B*U^2,0,
    Or.inr (Or.inr (Or.inl (by positivity))),?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hr,hi⟩ := coordinates a x t
  rw [hr,hi]
  have ht := he x hx
  unfold equation at ht
  linear_combination ht

theorem enough (hp : Regular P) (hw : Agreement P W)
    (hd : LinearRows P W) (hn : 3 ≤ P.card) (ha : a∈P) (hb : b∈P) (hab : a ≠ b)
    (hz : (W a).eval (slope a b) ≠ 0) : OnConic P := by
  obtain ⟨c,K,h⟩ := factor hp hw hd ha hb hab hn
  exact conic_of_eq hz
    fun _ hx => offset h hx (relative (hp.re_ne ha hb hab)) _

theorem linear_conic (hp : Regular P) (hw : Signed P W)
    (hd : LinearRows P W) (hn : 3 ≤ P.card) : OnConic P := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < P.card by omega)
  exact enough hp hw.toAgreement hd hn ha hb hab (hw.nz _ ha _ hb hab)

end Blade

end Directions
