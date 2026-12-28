module

public import Directions.Reduction.SlabTail
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exact integrals for a piecewise cubic majorant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory intervalIntegral
variable {f : ℝ → ℝ}

theorem cap_integral :
    (∫ u : ℝ in (1 / 2)..1, (u - 1 / 2) * cap u) = 179 / 1024 := by
  let F (u : ℝ) := -3 / 4 * (1 - u) + 15 / 16 * (1 - u) ^ 2 -
    11 / 32 * (1 - u) ^ 3 + 9 / 64 * (1 - u) ^ 4
  have der (u : ℝ) : HasDerivAt F ((u - 1 / 2) * cap u) u := by
    have h := (hasDerivAt_id' u).const_sub 1
    convert (((h.const_mul (-3 / 4)).add ((h.pow 2).const_mul (15 / 16))).sub
        ((h.pow 3).const_mul (11 / 32))).add ((h.pow 4).const_mul (9 / 64)) using 1
    unfold cap
    norm_num
    ring
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun u _ => der u)
    (by unfold cap; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [F]

theorem left_integral (z : ℝ) :
    (∫ u : ℝ in 0..(7 / 20), (1 / 5 - u) * z) = 7 / 800 * z := by
  let F (u : ℝ) := (u / 5 - u ^ 2 / 2) * z
  have der (u : ℝ) : HasDerivAt F ((1 / 5 - u) * z) u := by
    have h := hasDerivAt_id' u
    convert ((h.div_const 5).sub ((h.pow 2).div_const 2)).mul_const z using 1
    norm_num
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun u _ => der u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [F]

theorem middle_integral (z : ℝ) :
    (∫ u : ℝ in (7 / 20)..(1 / 2), (u - 1 / 2) * z) = -9 / 800 * z := by
  let F (u : ℝ) := ((u - 1 / 2) ^ 2 / 2) * z
  have der (u : ℝ) : HasDerivAt F ((u - 1 / 2) * z) u := by
    convert ((((hasDerivAt_id' u).sub_const (1 / 2)).pow 2).div_const 2).mul_const z using 1
    norm_num
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun u _ => der u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [F]

end Slab

end Directions
