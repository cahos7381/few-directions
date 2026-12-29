module

public import Directions.Arithmetic.Arithmetic28PrimeProduct
public import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Mertens' third theorem

The proof up to and including this module imports only Mathlib and the
preceding analytic modules. It is independent of the geometry of slopes.
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory
open ArithmeticFunction hiding log id
open scoped Topology Classical

namespace Directions.Arithmetic.Mertens

lemma prime_factors_factorial (n : ℕ) : n.factorial.primeFactors = n.primesLE := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
    fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, (Nat.factorial_pos _).ne'⟩⟩

lemma factorial_ratio (n : ℕ) :
    ((n.factorial.totient:ℝ) / n.factorial) = ∏ p ∈ n.primesLE, (1 - (p:ℝ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors n.factorial)
  push_cast at h
  rw [h, prime_factors_factorial, mul_div_cancel_left₀ _ (by positivity)]

private lemma exp_prime_log (n : ℕ) :
    exp (primeLog n) = ∏ p ∈ n.primesLE, (1 - (p:ℝ)⁻¹) := by
  have h (p : ℕ) (hp : p ∈ n.primesLE) : 0 < 1 - (p:ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt))
  rw [primeLog, ← Real.log_prod (fun p hp => (h p hp).ne'), Real.exp_log (prod_pos h)]

/-- Mertens' third theorem, with an integer cutoff and the exact constant. -/
theorem product_limit :
    Tendsto (fun n : ℕ => log n * ∏ p ∈ n.primesLE, (1 - (p:ℝ)⁻¹))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  refine (Real.continuous_exp.continuousAt.tendsto.comp prime_log_limit).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [Real.exp_add, exp_prime_log, Real.exp_log (Real.log_pos (by exact_mod_cast hn))]

/-- The factorial form used in the degree problem. -/
theorem factorial_limit :
    Tendsto (fun n : ℕ => log n * ((n.factorial.totient:ℝ) / n.factorial))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  simp_rw [factorial_ratio]
  exact product_limit

end Directions.Arithmetic.Mertens
