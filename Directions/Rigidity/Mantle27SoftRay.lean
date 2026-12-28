module

public import Directions.Rigidity.Mantle27SoftSmooth

/-!
# Directional derivatives of the radial log kernel up to second order
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.BandGap


open Real Metric
open scoped ComplexConjugate
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {r t : ℝ} {z w a : ℂ} {K : Set ℂ} {σ : ℂ → ℝ}

namespace Radial

def ratio (r : ℝ) (z : ℂ) : ℝ := ‖z‖^2/r^2

def ray (r : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (r^2)⁻¹ • ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
    (z.im • Complex.imCLM + z.im • Complex.imCLM))

theorem ray_apply (r : ℝ) (z v : ℂ) :
    ray r z v = 2 * (z.re*v.re + z.im*v.im) / r^2 := by
  change (r^2)⁻¹ * ((z.re*v.re + z.re*v.re) + (z.im*v.im + z.im*v.im)) = _
  ring

theorem ray_symm (r : ℝ) (z v : ℂ) : ray r z v = ray r v z := by
  rw [ray_apply,ray_apply]
  ring

theorem has_ratio (r : ℝ) (w z : ℂ) :
    HasFDerivAt (fun x => ratio r (x-w)) (ray r (z-w)) z := by
  have hx := Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const w)
  have hy := Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const w)
  simp_rw [ratio,Complex.sq_norm,Complex.normSq_apply,div_eq_mul_inv]
  exact ((hx.mul hx).add (hy.mul hy)).mul_const _

theorem along_family (hr : 0 < r) (v z w : ℂ) :
    along family v z (w,r) = slope (ratio r (z-w)) * ray r (z-w) v := by
  have h := ((has_profile _).comp_hasFDerivAt z (has_ratio r w z)).const_add (log r)
  have he : (fun x => family x (w,r)) = (fun x => log r + profile (ratio r (x-w))) :=
    funext fun x => soft_eq hr _
  unfold along partialMap
  rw [he]
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h.fderiv

theorem twice_along (hr : 0 < r) (v z w : ℂ) :
    along (along family v) v z (w,r) =
      bend (ratio r (z-w)) * (ray r (z-w) v)^2 +
      slope (ratio r (z-w)) * ray r v v := by
  have hd := (has_slope _).comp_hasFDerivAt z (has_ratio r w z)
  have he : (fun x => along family v x (w,r)) =
      (slope ∘ fun x => ratio r (x-w)) * (fun x => ray r v (x-w)) := by
    funext x
    rw [along_family hr,ray_symm r (x-w)]
    rfl
  have hl : HasFDerivAt (fun x => ray r v (x-w)) (ray r v) z :=
    (ray r v).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const w)
  change fderiv ℝ (fun x => along family v x (w,r)) z v = _
  rw [he,(hd.mul hl).fderiv]
  change slope (ratio r (z-w)) * ray r v v + ray r v (z-w) *
    (bend (ratio r (z-w)) * ray r (z-w) v) = _
  rw [ray_symm r v (z-w)]
  ring

end Radial

end Directions.BandGap
