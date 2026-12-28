module

public import Directions.Rigidity.BandGapCauchyScale

/-!
# A scale-explicit quadratic-tail bound using only local density and total mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


theorem tail_large (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) (hA : 0 ≤ A)
    (hR : 0 < R) (hr : 0 < r) (h : R ≤ 2*r) :
    quadraticTail μ z r ≤ 4*A*r + μ.real Set.univ*(2*r/R)^2 := by
  have ht : 1 ≤ 2*r/R := (one_le_div hR).mpr h
  refine (quadratic_total μ z hr).trans ((le_add_of_nonneg_left (by positivity)).trans' ?_)
  exact le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ ht)

theorem tail_iterate [IsFiniteMeasure μ] (h : lightUntil μ z A R)
    (hA : 0 ≤ A) (hR : 0 < R) (hr : 0 < r) (n : ℕ) (hn : R ≤ 2^n*r) :
    quadraticTail μ z r ≤ 4*A*r + μ.real Set.univ*(2*r/R)^2 := by
  induction n generalizing r with
  | zero =>
    simp only [pow_zero,one_mul] at hn
    exact tail_large μ z hA hR hr (by linarith)
  | succ n ih =>
    rcases le_total R (2*r) with hh|hh
    · exact tail_large μ z hA hR hr hh
    have ht : 0 < 2*r := by positivity
    have hm : R ≤ 2^n*(2*r) := by simpa only [pow_succ,mul_assoc] using hn
    refine (tail_scale μ z hr).trans ?_
    refine (add_le_add (h _ ht hh) (mul_le_mul_of_nonneg_left (ih ht hm)
      (by norm_num : (0:ℝ) ≤ 1/4))).trans_eq ?_
    ring

theorem light_tail [IsFiniteMeasure μ] (h : lightUntil μ z A R)
    (hA : 0 ≤ A) (hR : 0 < R) (hr : 0 < r) :
    quadraticTail μ z r ≤ 4*A*r + μ.real Set.univ*(2*r/R)^2 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
  exact tail_iterate h hA hR hr n ((div_lt_iff₀ hr).mp hn).le

end BandGap

end Directions
