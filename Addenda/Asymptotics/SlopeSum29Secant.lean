module

public import Lift30.Background.Orders.Corona28Period
public import Addenda.Asymptotics.SlopeSum29Hyper
public import Directions.Arithmetic.Arithmetic28Conic

/-!
# A rectangular hyperbola from two fixed points of an ellipse

Subtract two divided secant equations. The coefficient of the mixed
term is nonzero in every chart with distinct horizontal coordinates.
The same calculation applies to any conic with nonzero vertical
quadratic coefficient.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

variable {P : Finset ℂ} {p q z : ℂ} {a b c d e f u v : ℝ}

theorem equation (h : OnEllipse P) :
    ∃ a b c d e f : ℝ, 0 < c ∧ ∀ p ∈ P, quadValue a b c d e f p = 0 := by
  obtain ⟨F,hF⟩ := h
  let U := F.linear 1
  let V := F.linear Complex.I
  let W := F 0
  let pol (x y : ℂ) := 2*(x.re*y.re + x.im*y.im)
  have hv : V ≠ 0 := (map_ne_zero_iff F.linear F.linear.injective).mpr Complex.I_ne_zero
  refine ⟨Complex.normSq U,pol U V,Complex.normSq V,pol U W,pol V W,Complex.normSq W-1,
    Complex.normSq_pos.mpr hv,fun p hp => ?_⟩
  have hh := (Complex.sq_norm (F p)).symm.trans (congrArg (· ^ 2) (hF p hp))
  rw [affine_coords F p] at hh
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul] at hh
  simp only [quadValue,U,V,W,pol,Complex.normSq_apply]
  linarith only [hh]

theorem rise (hp : p.re ≠ z.re) : z.im-p.im = slope p z*(z.re-p.re) := by
  rcases hp.lt_or_gt with h|h
  · rw [slope_eq h,div_mul_cancel₀ _ (sub_ne_zero.mpr hp.symm)]
  rw [slope_symm,slope_eq h,show z.re-p.re = -(p.re-z.re) by ring,mul_neg,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hp),neg_sub]

theorem secant (hp : p.re ≠ z.re) (hs : z.im-p.im = u*(z.re-p.re))
    (hp' : quadValue a b c d e f p = 0) (hz : quadValue a b c d e f z = 0) :
    a*(z.re+p.re)+b*(z.im+p.re*u)+c*u*(z.im+p.im)+d+e*u = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hp.symm)
  unfold quadValue at hp' hz
  linear_combination hz-hp'-(b*p.re+c*(z.im+p.im)+e)*hs

theorem paired (hp : p.re ≠ z.re) (hq : q.re ≠ z.re)
    (hp' : quadValue a b c d e f p = 0) (hq' : quadValue a b c d e f q = 0)
    (hz : quadValue a b c d e f z = 0) :
    c*(p.re-q.re)*slope p z*slope q z+
      (b*p.re+c*(p.im+q.im)+e)*slope p z-
      (b*q.re+c*(p.im+q.im)+e)*slope q z+a*(p.re-q.re) = 0 := by
  have h₁ := rise hp
  have h₂ := rise hq
  have hu := secant hp h₁ hp' hz
  have hv := secant hq h₂ hq' hz
  linear_combination hu-hv+c*(slope q z)*h₁-c*(slope p z)*h₂

theorem bilinear {k : ℝ} (hk : k ≠ 0)
    (h : k*u*v+b*u-c*v+a = 0) :
    (u-c/k)*(v-(-b/k)) = -(a*k+b*c)/k^2 := by
  field_simp
  linear_combination k*h

end Directions.SlopeSum
