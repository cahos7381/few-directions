module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The bounded remainder in Mertens' first estimate

Count a divisor before summing over its multiples. Replacing the resulting
floor by the quotient costs at most Chebyshev's psi function.
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory
open ArithmeticFunction hiding log id
open scoped Topology Classical

namespace Directions.Arithmetic.Mertens

/-- We use the Mangoldt weight so that powers of primes need no special
treatment until the very last step of the product theorem. -/
def weight (d : ℕ) : ℝ := Λ d / d

def mass (x : ℝ) : ℝ := ∑ d ∈ Icc 0 ⌊x⌋₊, weight d

def atom (d : ℕ) : ℝ := (log d)⁻¹ * weight d

def total (x : ℝ) : ℝ := ∑ d ∈ Icc 0 ⌊x⌋₊, atom d

@[simp] lemma weight_zero : weight 0 = 0 := by simp [weight]
@[simp] lemma weight_one : weight 1 = 0 := by simp [weight]
@[simp] lemma atom_zero : atom 0 = 0 := by simp [atom]
@[simp] lemma atom_one : atom 1 = 0 := by simp [atom]

lemma atom_nonneg (d : ℕ) : 0 ≤ atom d := by
  exact mul_nonneg (inv_nonneg.mpr (log_natCast_nonneg _))
    (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))

private lemma count_fibres (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, (⌊x / d⌋₊ : ℝ) * Λ d := by
  have aux (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) :
      log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, if d ∣ n then Λ d else 0 := by
    rw [← vonMangoldt_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    obtain ⟨hn, hn'⟩ := mem_Ioc.mp hn
    ext d
    rw [mem_filter, mem_Ioc]
    exact ⟨fun hd => ⟨⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1).trans hn'⟩, (Nat.mem_divisors.mp hd).1⟩,
      fun hd => Nat.mem_divisors.mpr ⟨hd.2, hn.ne'⟩⟩
  rw [sum_congr rfl aux, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, Nat.floor_div_natCast, nsmul_eq_mul]

private lemma count_range {x : ℝ} (hx : 0 ≤ x) :
    let a := ∑ n ∈ Ioc 0 ⌊x⌋₊, log n
    a ≤ x * mass x ∧ x * mass x ≤ a + Chebyshev.psi x := by
  dsimp only
  rw [count_fibres, mass, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), weight_zero,
    zero_add, mul_sum, Chebyshev.psi, ← sum_add_distrib]
  have he (d : ℕ) : x * weight d = x / d * Λ d := by unfold weight; ring
  constructor
  · refine sum_le_sum fun d _ => ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) vonMangoldt_nonneg
  · refine sum_le_sum fun d _ => ?_
    rw [he, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le vonMangoldt_nonneg

/-- A uniform bound on the first remainder suffices for the limit. -/
theorem mass_error {x : ℝ} (hx : 1 ≤ x) : |mass x - log x| ≤ 12 := by
  have hx0 : 0 < x := by linarith
  have h₁ := Real.le_sum_log' hx
  have h₂ := Real.sum_log_le hx
  have h₃ := Chebyshev.psi_le_const_mul_self hx0.le
  obtain ⟨h₄, h₅⟩ := count_range hx0.le
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hx0
    linarith
  · apply le_of_mul_le_mul_left _ hx0
    linarith [Real.log_le_self hx0.le,
      mul_le_mul_of_nonneg_right (Real.log_le_self (show (0:ℝ)≤4 by norm_num)) hx0.le]

end Directions.Arithmetic.Mertens
