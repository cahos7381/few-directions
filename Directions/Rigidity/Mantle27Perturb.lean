module

public import Directions.Rigidity.Trace27EntropyGrid

/-!
# Exact derivatives of a quadratic perturbation of a real potential
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Wolff


open Complex Metric
variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h δ r t R M C x y : ℝ}

def perturb (u : ℂ → ℝ) (t : ℝ) (z : ℂ) : ℝ := u z + t * ‖z‖^2

theorem perturb_smooth (hu : ContDiff ℝ 2 u) (t : ℝ) : ContDiff ℝ 2 (perturb u t) := by
  unfold perturb
  simp_rw [Complex.sq_norm,Complex.normSq_apply]
  have hx := Complex.reCLM.contDiff (n := (2 : WithTop ℕ∞))
  have hy := Complex.imCLM.contDiff (n := (2 : WithTop ℕ∞))
  exact hu.add (contDiff_const.mul ((hx.mul hx).add (hy.mul hy)))

theorem perturb_dx (hu : ContDiff ℝ 2 u) (t : ℝ) :
    dx (perturb u t) = fun z => dx u z + (2*t)*z.re := by
  funext z
  have hd := deriv_real ((perturb_smooth hu t).differentiable (by decide)) z.re z.im
  apply hd.unique
  simp only [perturb,Complex.sq_norm,Complex.normSq_apply]
  have hs := deriv_real (hu.differentiable (by decide)) z.re z.im
  have hi := hasDerivAt_id' z.re
  convert hs.add (((hi.mul hi).add_const (z.im*z.im)).const_mul t) using 1
  ring

theorem perturb_dy (hu : ContDiff ℝ 2 u) (t : ℝ) :
    dy (perturb u t) = fun z => dy u z + (2*t)*z.im := by
  funext z
  have hd := deriv_imag ((perturb_smooth hu t).differentiable (by decide)) z.re z.im
  apply hd.unique
  simp only [perturb,Complex.sq_norm,Complex.normSq_apply]
  have hs := deriv_imag (hu.differentiable (by decide)) z.re z.im
  have hi := hasDerivAt_id' z.im
  convert hs.add (((hi.mul hi).const_add (z.re*z.re)).const_mul t) using 1
  ring

theorem perturb_dxx (hu : ContDiff ℝ 2 u) (t : ℝ) (z : ℂ) :
    dx (dx (perturb u t)) z = dx (dx u) z + 2*t := by
  have hd := deriv_real ((partial_c1 (perturb_smooth hu t) 1).differentiable one_ne_zero) z.re z.im
  apply hd.unique
  change HasDerivAt (fun x => dx (perturb u t) ⟨x,z.im⟩) _ _
  rw [perturb_dx hu]
  have hs := deriv_real ((partial_c1 hu 1).differentiable one_ne_zero) z.re z.im
  convert hs.add ((hasDerivAt_id' z.re).const_mul (2*t)) using 1
  · rfl
  rw [mul_one]
  rfl

theorem perturb_dyy (hu : ContDiff ℝ 2 u) (t : ℝ) (z : ℂ) :
    dy (dy (perturb u t)) z = dy (dy u) z + 2*t := by
  have hd := deriv_imag ((partial_c1 (perturb_smooth hu t) I).differentiable one_ne_zero) z.re z.im
  apply hd.unique
  change HasDerivAt (fun y => dy (perturb u t) ⟨z.re,y⟩) _ _
  rw [perturb_dy hu]
  have hs := deriv_imag ((partial_c1 hu I).differentiable one_ne_zero) z.re z.im
  convert hs.add ((hasDerivAt_id' z.im).const_mul (2*t)) using 1
  · rfl
  rw [mul_one]
  rfl

theorem perturb_lap (hu : ContDiff ℝ 2 u) (t : ℝ) (z : ℂ) :
    lap (perturb u t) z = lap u z + 4*t := by
  rw [lap,lap,perturb_dxx hu,perturb_dyy hu]
  ring

theorem perturb_mixed (hu : ContDiff ℝ 2 u) (t : ℝ) (z : ℂ) :
    dy (dx (perturb u t)) z = dy (dx u) z := by
  have hd := deriv_imag ((partial_c1 (perturb_smooth hu t) 1).differentiable one_ne_zero) z.re z.im
  apply hd.unique
  change HasDerivAt (fun y => dx (perturb u t) ⟨z.re,y⟩) _ _
  rw [perturb_dx hu]
  exact (deriv_imag ((partial_c1 hu 1).differentiable one_ne_zero) z.re z.im).add_const ((2*t)*z.re)

end Directions.Wolff
