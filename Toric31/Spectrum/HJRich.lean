/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.HeightComplex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

variable {k a j u : ℕ}

theorem totient_product (a b : ℕ) : (a*b).totient≤a*b.totient := by
  induction a using Nat.recOnMul generalizing b with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p∣b
    · exact (Nat.totient_mul_of_dvd h).le
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  | mul x y hx hy =>
    rw [mul_assoc,mul_assoc]
    exact (hx _).trans (Nat.mul_le_mul_left x (hy _))

theorem totient_dyadic (hm : 0<m) (hdv : ∀ i∈Ioc m (2*m),i∣n) :
    n.totient ≤ 2*∑ i∈Ioc m (2*m), (n/i).totient := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m*n.totient = ∑ _i∈Ioc m (2*m), n.totient := by
      rw [sum_const,Nat.card_Ioc,smul_eq_mul,show 2*m-m=m by omega]
    _ ≤ ∑ i∈Ioc m (2*m), (2*m)*(n/i).totient := by
      apply sum_le_sum
      intro i hi
      have ht := totient_product i (n/i)
      rw [Nat.mul_div_cancel' (hdv i hi)] at ht
      exact ht.trans (Nat.mul_le_mul_right _ (mem_Ioc.mp hi).2)
    _ = m*(2*∑ i∈Ioc m (2*m), (n/i).totient) := by rw [←mul_sum]; ring

theorem totient_blocks (hdv : ∀ i∈Ioc 0 (2^k),i∣n) :
    k*n.totient ≤ 2*∑ i∈Ioc 0 (2^k), (n/i).totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hdv ⊢
    have hu : Ioc 0 (2*2^k) = Ioc 0 (2^k) ∪ Ioc (2^k) (2*2^k:ℕ) := by
      ext i
      simp only [mem_Ioc,mem_union]
      omega
    have hd : Disjoint (Ioc 0 (2^k)) (Ioc (2^k) (2*2^k:ℕ)) := by
      refine disjoint_left.mpr (fun i hi hi' => ?_)
      exact (mem_Ioc.mp hi').1.not_ge (mem_Ioc.mp hi).2
    rw [hu] at hdv ⊢
    rw [sum_union hd,mul_add,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hdv i (mem_union_left _ hi)))
      (totient_dyadic (by positivity) (fun i hi => hdv i (mem_union_right _ hi)))

/-- An explicit elementary supply of orders whose ratio to their totient is large. -/
theorem rich (k : ℕ) : ∃ f : ℕ, 0<f ∧ k*f.totient≤f := by
  let F := (2^(2*k) : ℕ).factorial
  have hp : 0<F := Nat.factorial_pos _
  have hdv (i : ℕ) (hi : i∈Ioc 0 (2^(2*k) : ℕ)) : i∣F :=
    Nat.dvd_factorial (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2
  have hs : Ioc 0 (2^(2*k)) ⊆ F.divisors :=
    fun i hi => Nat.mem_divisors.mpr ⟨hdv i hi,hp.ne'⟩
  have hb := totient_blocks hdv
  have hl := sum_le_sum_of_subset (f:=fun i => (F/i).totient) hs
  rw [Nat.sum_div_divisors F Nat.totient,Nat.sum_totient] at hl
  refine ⟨F,hp,Nat.le_of_mul_le_mul_left ?_ (by decide : 0<2)⟩
  rw [←mul_assoc]
  exact hb.trans (Nat.mul_le_mul_left _ hl)

end Toric.Joint

end ComplexGap


end Directions.Critical
