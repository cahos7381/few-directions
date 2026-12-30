module

public import Directions.Occupancy.Basic

/-!
# Pair energies for complex data on a finite set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Gauge

open scoped Classical
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

def power (S : Finset ι) (x : ι → ℂ) : ℝ :=
  ∑ i∈S, normSq (x i)

def scatter (S : Finset ι) (x : ι → ℂ) : ℝ :=
  ∑ i∈S, ∑ j∈S, normSq (x i - x j)

theorem power_nonneg (S : Finset ι) (x : ι → ℂ) : 0 ≤ power S x :=
  sum_nonneg (fun _ _ => normSq_nonneg _)

theorem power_zero (h : power S x = 0) (hi : i∈S) : x i = 0 :=
  normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)).mp h i hi)

theorem power_pos (hi : i∈S) (hx : x i ≠ 0) : 0 < power S x :=
  (power_nonneg S x).lt_of_ne fun h => hx (power_zero h.symm hi)

theorem power_scale (a : ℂ) (S : Finset ι) (x : ι → ℂ) :
    power S (fun i => a*x i) = normSq a * power S x := by
  simp [power,normSq_mul,mul_sum]

theorem scatter_eq (S : Finset ι) (x : ι → ℂ) :
    scatter S x = 2*(S.card:ℝ)*power S x - 2*normSq (∑ i∈S, x i) := by
  have h : ∑ i∈S, ∑ j∈S, (x i * conj (x j)).re = normSq (∑ i∈S, x i) := by
    simp only [← re_sum,← mul_sum,← sum_mul,← map_sum,mul_conj,ofReal_re]
  simp only [scatter,normSq_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,power,h]
  ring

theorem scatter_le (S : Finset ι) (x : ι → ℂ) :
    scatter S x ≤ 2*(S.card:ℝ)*power S x := by
  rw [scatter_eq]
  exact sub_le_self _ (mul_nonneg (by norm_num) (normSq_nonneg _))

theorem scatter_centered (h : ∑ i∈S, x i = 0) :
    scatter S x = 2*(S.card:ℝ)*power S x := by
  simp [scatter_eq,h]

def gram (S : Finset ι) (x y : ι → ℂ) : ℂ :=
  ∑ i∈S, x i * conj (y i)

theorem gram_self (S : Finset ι) (x : ι → ℂ) : gram S x x = (power S x:ℂ) := by
  simp [gram,mul_conj,power,ofReal_sum]

theorem gram_const (S : Finset ι) (x y : ι → ℂ) (a : ℂ) :
    gram S (fun i => a*x i) y = a*gram S x y := by
  simp only [gram,mul_sum,mul_assoc]

theorem gram_sub (S : Finset ι) (x y z : ι → ℂ) :
    gram S (fun i => x i - y i) z = gram S x z - gram S y z := by
  simp only [gram,sum_sub_distrib,sub_mul]

theorem power_ortho (ho : gram S x y = 0) (a : ℂ) :
    power S (fun i => a*x i + y i) = normSq a * power S x + power S y := by
  have ht : ∑ i∈S, (a*x i * conj (y i)).re = 0 := by
    rw [← re_sum]
    change (gram S (fun i => a*x i) y).re = 0
    rw [gram_const,ho,mul_zero,zero_re]
  simp only [power,normSq_add,sum_add_distrib,← mul_sum,ht,normSq_mul,mul_zero,add_zero]

end Gauge

end Directions
