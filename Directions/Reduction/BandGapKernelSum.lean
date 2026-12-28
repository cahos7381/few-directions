module

public import Directions.Reduction.BandGapKernelEdges

/-!
# The two label moments and antisymmetrization of the kernel sum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε B : ℝ} {U : ℂ → ℂ} {w : ℂ → ℝ}

def labelMoment (V : Finset ℂ) (M : ℂ → ℝ) (k : ℕ) : ℂ :=
  ∑ d ∈ V, (M d : ℂ) * d ^ k

def sideSum (P V : Finset ℂ) (M : ℂ → ℝ) (U : ℂ → ℂ) (w : ℂ → ℝ) : ℂ :=
  ∑ d ∈ V, ((2*M d : ℝ) : ℂ) * (∑ p ∈ P, (along (U d) p : ℂ) * lifted (U d) w p)

theorem label_bound (h : System P V E M t (2*q) ε) (hu : Supports V U) (k : ℕ) :
    ‖labelMoment V M k‖ ≤ ∑ d ∈ V, M d := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  have hn : ‖d‖ = 1 := by
    rw [← (hu d hd).2, code_unit (hu d hd).1, norm_pow, (hu d hd).1, one_pow]
  rw [norm_mul, norm_pow, hn, one_pow, mul_one, norm_real, Real.norm_of_nonneg (h.nonneg _ hd)]

theorem side_identity (hu : Supports V U) :
    sideSum P V M U w = ∑ p ∈ P,
      (labelMoment V M 1 * p + labelMoment V M 2 * conj p) * (w p : ℂ) := by
  simp only [sideSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [labelMoment, pow_one, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have he := along_complex (hu d hd).1 p
  rw [(hu d hd).2] at he
  rw [lifted]
  push_cast
  linear_combination (M d : ℂ) * (w p : ℂ) * he

theorem pair_identity :
    (∑ e ∈ P ×ˢ P, kernelPair w e) =
      ∑ p ∈ P, 2 * (∑ z ∈ P, spin (p-z)) * (w p : ℂ) := by
  rw [sum_product]
  simp only [kernelPair, mul_sub, sum_sub_distrib]
  have he : (∑ p ∈ P, ∑ z ∈ P, spin (p-z) * (w z : ℂ)) =
      -∑ p ∈ P, ∑ z ∈ P, spin (p-z) * (w p : ℂ) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← neg_sub p z, spin_odd, neg_mul]
  rw [he, sub_neg_eq_add, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul, two_mul, add_mul]

end BandGap

end Directions
