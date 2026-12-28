module

public import Directions.Rigidity.Mantle27SoftRay

/-!
# Identification of the Cauchy kernel and of the positive Laplacian density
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

theorem cauchy_factor (hr : 0 < r) (z : ℂ) :
    softCauchy r z = conj z * ((2 * slope (ratio r z) / r^2 : ℝ) : ℂ) := by
  simp only [softCauchy,slope,ratio,square_le hr]
  by_cases h : ‖z‖ ≤ r
  · rw [ite_eq_left h,ite_eq_left h]
    congr 2
    ring
  rw [ite_eq_right h,ite_eq_right h,Complex.inv_def,Complex.normSq_eq_norm_sq]
  congr 2
  have hn := (hr.trans (lt_of_not_ge h)).ne'
  field_simp

theorem family_grad (hr : 0 < r) (z w : ℂ) :
    ((along family 1 z (w,r) : ℝ) : ℂ) -
      Complex.I * ((along family Complex.I z (w,r) : ℝ) : ℂ) = softCauchy r (z-w) := by
  rw [along_family hr,along_family hr,cauchy_factor hr,ray_apply,ray_apply]
  apply Complex.ext <;>
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,
      Complex.I_re,Complex.I_im] <;> ring

theorem trace_profile (t : ℝ) : slope t + bend t * t = max (1-t) 0 := by
  rw [slope,bend]
  by_cases h : t ≤ 1
  · rw [ite_eq_left h,ite_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [ite_eq_right h,ite_eq_right h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have ht : t ≠ 0 := by linarith
  field_simp
  ring

theorem ray_sq (r : ℝ) (z : ℂ) :
    (ray r z 1)^2 + (ray r z Complex.I)^2 = 4/r^2 * ratio r z := by
  simp only [ray_apply,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,ratio,
    Complex.sq_norm,Complex.normSq_apply]
  ring

theorem family_lap (hr : 0 < r) (z w : ℂ) :
    along (along family 1) 1 z (w,r) +
      along (along family Complex.I) Complex.I z (w,r) = softLap r (z-w) := by
  rw [twice_along hr,twice_along hr,softLap]
  change _ = 4/r^2 * max (1-ratio r (z-w)) 0
  rw [← trace_profile]
  have hx : ray r 1 1 = 2/r^2 := by simp [ray_apply]
  have hy : ray r Complex.I Complex.I = 2/r^2 := by simp [ray_apply]
  rw [hx,hy]
  have h := ray_sq r (z-w)
  linear_combination bend (ratio r (z-w)) * h

end Radial

end Directions.BandGap
