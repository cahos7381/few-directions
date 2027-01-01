/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGPair
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

open Complex
variable [Fintype ι]

private theorem moment_pos (w : ι → ℝ) (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, w i * w j * (((r:ℂ) * z i * conj (z j))^n / (n:ℂ)).re := by
  let a := fun i => (w i:ℂ)*z i ^ n
  let c := r^n/(n:ℝ)
  have hc : 0 ≤ c := by unfold c;positivity
  have he (i j : ι) :
      w i*w j*(((r:ℂ)*z i*conj (z j))^n/(n:ℂ)).re =
        ((c:ℂ) * (a i * conj (a j))).re := by
    rw [←Complex.re_ofReal_mul,show c=r^n/(n:ℝ) by rfl]
    congr 1
    unfold a
    push_cast
    rw [map_mul,conj_ofReal,map_pow,mul_pow,mul_pow]
    ring
  simp only [he,←Complex.re_sum,←Finset.mul_sum,←map_sum,←Finset.sum_mul]
  rw [mul_conj,←ofReal_mul,ofReal_re]
  exact mul_nonneg hc (normSq_nonneg _)

/-- The regularized logarithmic kernel of the closed unit disk has
nonpositive total energy for arbitrary real weights. -/
theorem kernel_nonpos (w : ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    (∑ i, ∑ j, w i*w j*Real.log ‖1 - (r:ℂ)*z i*conj (z j)‖) ≤ 0 := by
  let g (i j : ι) := (r:ℂ)*z i*conj (z j)
  have hg (i j : ι) : ‖g i j‖ < 1 := by
    unfold g
    rw [norm_mul,norm_mul,norm_conj,norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact ((mul_le_of_le_one_right (by positivity) (hz j)).trans
      (mul_le_of_le_one_right hr (hz i))).trans_lt hu
  let f (i j : ι) (n : ℕ) := w i*w j*((g i j)^n/(n:ℂ)).re
  have hh (i j : ι) : HasSum (f i j) (-(w i*w j*Real.log ‖1-g i j‖)) := by
    have h := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log (hg i j))).mul_left (w i*w j)
    rwa [neg_re,Complex.log_re,mul_neg] at h
  have he : HasSum (fun n => ∑ i, ∑ j, f i j n)
      (∑ i, ∑ j, -(w i*w j*Real.log ‖1-g i j‖)) := by
    exact hasSum_sum fun i _ => hasSum_sum fun j _ => hh i j
  have hn := he.nonneg (moment_pos w z hr)
  simp only [sum_neg_distrib,neg_nonneg] at hn
  exact hn

end ComplexGap.Dob


end Directions.Critical
