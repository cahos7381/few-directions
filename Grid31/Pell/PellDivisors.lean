/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridInput
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace DivisorEstimate

theorem sq_le {a : ℕ} (ha : 4 ≤ a) : a^2 ≤ 2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

theorem powers {k a : ℕ} (hk : 0 < k) (ha : k*(2*k+4) ≤ a) : (a+1)^k ≤ 2^a := by
  let j := a/k
  have hj : 2*k+4 ≤ j := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact ha)
  have h₁ : a+1 ≤ (j+1)*k := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a/k)) hk)
  have h₂ : (j+1)*k ≤ j^2 := by nlinarith
  have h₃ := Nat.pow_le_pow_left ((h₁.trans h₂).trans (sq_le (by omega))) k
  rw [← pow_mul] at h₃
  exact h₃.trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a k))

def factor (k : ℕ) := (k*(2*k+4)+1)^k

theorem one (k : ℕ) : 1 ≤ factor k := Nat.one_le_pow k _ (Nat.succ_pos _)

theorem single (k p a : ℕ) (hk : 0 < k) (hp : p.Prime) :
    (a+1)^k ≤ (if p < 2^k then factor k else 1) * p^a := by
  split
  · by_cases h : k*(2*k+4) ≤ a
    · exact ((powers hk h).trans (Nat.pow_le_pow_left hp.two_le a)).trans
        (Nat.le_mul_of_pos_left _ (one k))
    exact (Nat.pow_le_pow_left (show a+1 ≤ k*(2*k+4)+1 by omega) k).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos))
  · rename_i h
    rw [one_mul]
    have hh := Nat.pow_le_pow_left (show a+1 ≤ 2^a from Nat.lt_two_pow_self) k
    rw [← pow_mul,mul_comm, pow_mul] at hh
    exact hh.trans (Nat.pow_le_pow_left (le_of_not_gt h) _)

theorem global (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    n.divisors.card^k ≤ factor k ^ (2^k) * n := by
  have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hf : (∏ p ∈ n.primeFactors, if p < 2^k then factor k else 1) ≤
      factor k ^ (2^k) := by
    rw [← prod_filter,prod_const]
    apply Nat.pow_le_pow_right (one k)
    exact (card_le_card (t:=range (2^k)) (fun p h => mem_range.mpr
      (mem_filter.mp h).2)).trans_eq (card_range _)
  rw [Nat.card_divisors hn.ne',← prod_pow]
  have hi := Finset.prod_le_prod (s:=n.primeFactors)
    (fun p hp => single k p (n.factorization p) hk (Nat.prime_of_mem_primeFactors hp))
  rw [prod_mul_distrib,he] at hi
  exact hi.trans (Nat.mul_le_mul_right n hf)

end DivisorEstimate

open DivisorEstimate in
theorem smallDivisors : SmallDivisors := by
  intro k
  let C := factor (k+1) ^ (2^(k+1))
  filter_upwards [eventually_ge_atTop (C^k+1)] with n hn
  rcases le_or_gt n.divisors.card C with h|h
  · exact (Nat.pow_le_pow_left h k).trans (by omega)
  have he : n.divisors.card^(k+1) ≤ C*n :=
    DivisorEstimate.global (k+1) n (by omega) (by omega)
  rw [pow_succ'] at he
  exact Nat.le_of_mul_le_mul_left
    (he.trans (Nat.mul_le_mul_right _ h.le)) (by omega)

end Directions.Grid
