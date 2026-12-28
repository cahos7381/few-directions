module

public import Directions.Reduction.BandGapKernelLimit

/-!
# First and second complex moments of a normalized finite point set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {P : Finset ℂ}

theorem sum_first_zero (hn : Isotropic P) : (∑ p ∈ P, p) = 0 := by
  have h₁ := (hn 1 norm_one).1
  have h₂ := (hn I norm_I).1
  apply Complex.ext
  · simpa [det, re_sum] using h₂
  · simpa [det, im_sum] using h₁

theorem mass_all (hn : Isotropic P) (u : ℂ) :
    mass P (det u) = ‖u‖ ^ 2 * P.card := by
  by_cases hu : u = 0
  · simp [hu, mass, det]
  let v : ℂ := u / (‖u‖ : ℂ)
  have hn' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv : ‖v‖ = 1 := by
    rw [show v = u / (‖u‖ : ℂ) from rfl, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self hn']
  have he (p : ℂ) : det u p = ‖u‖ * det v p := by
    have hu' : u = (‖u‖ : ℂ) * v := (mul_div_cancel₀ _ (by exact_mod_cast hn')).symm
    conv_lhs => rw [hu']
    simp only [det, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  rw [← (hn v hv).2, mass, mass, mul_sum]
  exact sum_congr rfl fun p _ => by rw [he, mul_pow]

theorem sum_second_zero (hn : Isotropic P) : (∑ p ∈ P, p ^ 2) = 0 := by
  have h₁ : ∑ p ∈ P, p.im ^ 2 = (P.card : ℝ) := by
    simpa [mass, det] using (hn 1 norm_one).2
  have h₂ : ∑ p ∈ P, p.re ^ 2 = (P.card : ℝ) := by
    simpa [mass, det] using (hn I norm_I).2
  have h₃ : ∑ p ∈ P, (p.im - p.re) ^ 2 = 2 * (P.card : ℝ) := by
    have h := mass_all hn (1+I)
    rw [Complex.sq_norm, normSq_apply] at h
    norm_num [det, mass] at h
    exact h
  apply Complex.ext
  · rw [re_sum, zero_re]
    have he (p : ℂ) : (p ^ 2).re = p.re ^ 2 - p.im ^ 2 := by simp only [pow_two, mul_re]
    simp only [he, sum_sub_distrib, h₁, h₂, sub_self]
  rw [im_sum, zero_im]
  calc
    _ = ∑ p ∈ P, (p.re ^ 2 + p.im ^ 2 - (p.im-p.re) ^ 2) := by
      refine sum_congr rfl fun p _ => ?_
      rw [pow_two, mul_im]
      ring
    _ = 0 := by rw [sum_sub_distrib, sum_add_distrib, h₁, h₂, h₃]; ring

end BandGap

end Directions
