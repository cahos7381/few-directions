/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCPrincipal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The real part of a nonlinear holomorphic germ detects angular variation. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

open Complex Metric

variable {f : ℂ → ℂ} {z w : ℂ} {r : ℝ}

theorem zero_direction (hf : HasDerivAt f w z) (u : ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, (f (z+t*u)).re=(f z).re) : (w*u).re=0 := by
  have h₀ : HasDerivAt (fun t : ℂ => z+t*u) u (↑(0:ℝ)) := by
    simpa using ((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const u).const_add z
  have h₁ : HasDerivAt (fun t : ℂ => f (z+t*u)) (w*u) (↑(0:ℝ)) :=
    HasDerivAt.comp _ (by simpa using hf) h₀
  have h₂ := h₁.real_of_complex
  have h₃ : HasDerivAt (fun _ : ℝ => (f z).re) (w*u).re 0 :=
    h₂.congr_of_eventuallyEq (h.mono fun _ ht => ht.symm)
  exact h₃.unique (hasDerivAt_const _ _)

theorem zero_im (hf : HasDerivAt f w z) (h : ∀ᶠ x in 𝓝 z, (f x).im=0) : w=0 := by
  have hh (u : ℂ) : (w*I*u).re=0 := by
    apply zero_direction (hf.mul_const I)
    have ht : Tendsto (fun t : ℝ => z+t*u) (𝓝 0) (𝓝 z) := by
      simpa using (show Continuous (fun t : ℝ => z+t*u) by fun_prop).continuousAt
        (x:=(0:ℝ)) |>.tendsto
    filter_upwards [ht.eventually h] with t he
    simp [he,h.self_of_nhds]
  apply Complex.ext
  · simpa [mul_assoc] using hh I
  simpa using hh 1

theorem linear_axis (hr : 0<r) (hf : DifferentiableOn ℂ f (ball 0 r)) (h₀ : f 0=0)
    (h : ∀ x∈ball (0:ℂ) r, ∀ y∈ball (0:ℂ) r, x.re=y.re → (f x).re=(f y).re) :
    ∀ x∈ball (0:ℂ) r, f x=deriv f 0*x := by
  have hm : (0:ℂ)∈ball 0 r := mem_ball_self hr
  have hp : IsPreconnected (ball (0:ℂ) r) := (convex_ball _ _).isPreconnected
  have h' : ∀ x∈ball (0:ℂ) r, (deriv f x).im=0 := by
    intro x hx
    have hx' := (hf.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    have ht : Tendsto (fun t : ℝ => x+t*I) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x+t*I) by fun_prop).continuousAt
        (x:=(0:ℝ)) |>.tendsto
    have he := zero_direction hx' I (by
      filter_upwards [ht.eventually (isOpen_ball.mem_nhds hx)] with t hh
      exact h _ hh _ hx (by simp))
    simpa using he
  have hd := hf.deriv isOpen_ball
  have he : Set.EqOn (deriv (deriv f)) 0 (ball (0:ℂ) r) := by
    intro x hx
    apply zero_im (hd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact h' y hy
  have hc : Set.EqOn (deriv fun x => f x-deriv f 0*x) 0 (ball (0:ℂ) r) := by
    intro x hx
    have hdx := (hf.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    have hv := hdx.sub ((hasDerivAt_id' x).const_mul (deriv f 0))
    simpa [Pi.sub_def,isOpen_ball.is_const_of_deriv_eq_zero hp hd he hx hm] using hv.deriv
  intro x hx
  have hdd : DifferentiableOn ℂ (fun y => f y-deriv f 0*y) (ball (0:ℂ) r) := by
    intro y hy
    exact (hf y hy).sub (by fun_prop)
  have hv := isOpen_ball.is_const_of_deriv_eq_zero hp hdd hc hx hm
  simpa [h₀,sub_eq_zero] using hv

end Amoeba

end ComplexGap

end Directions.Critical
