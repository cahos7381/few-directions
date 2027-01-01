/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedInfo

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! One-step deficits add across a block. Conjugating a translation
by the base multiplier adds at most two new losses at each step. -/

open Fibres Real

variable {A : Finset ℂ} {b C e : ℕ} {t : ℂ}

theorem scaled_step (hs : Step A (C*e) t) (ha : Action A e (b:ℂ)) (i : ℕ) :
    Step A ((C+2*i)*e) ((b:ℂ)^i*t) := by
  induction i with
  | zero => simpa using hs
  | succ i ih =>
    rw [pow_succ',mul_assoc,show (C+2*(i+1))*e=(C+2*i)*e+2*e by ring]
    exact ha.scale ih

theorem block_eq (A : Finset ℂ) (b m : ℕ) (t x : ℂ) :
    block A b m t x = ∑ i∈range m, digit A b ((b:ℂ)^i*t) x := by
  have hu := sum_range_sub' (fun i => log (size A (chain ((b:ℂ)^i*t)) x)) m
  simpa only [block,digit,pow_zero,one_mul,pow_succ',mul_assoc] using hu.symm

theorem positive_sum {I : Type*} (s : Finset I) (g : I → ℝ) :
    max (∑ i∈s, g i) 0 ≤ ∑ i∈s, max (g i) 0 :=
  max_le (sum_le_sum fun _ _ => le_max_left ..) (sum_nonneg fun _ _ => le_max_right ..)

theorem block_loss (hb : 2≤b) (ht : t≠0) (hs : Step A (C*e) t)
    (ha : Action A e (b:ℂ)) (m : ℕ) :
    (∑ x∈A, max ((m:ℝ)*log b - block A b m t x) 0) ≤
      ∑ i∈range m, ((b-1:ℕ):ℝ) * (((C+2*i)*e : ℕ):ℝ) := by
  calc
    _ ≤ ∑ x∈A, ∑ i∈range m, max (log b-digit A b ((b:ℂ)^i*t) x) 0 := by
      refine sum_le_sum fun x _ => ?_
      rw [block_eq,show (m:ℝ)*log b=∑ _i∈range m, log b by simp,←sum_sub_distrib]
      exact positive_sum _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => deficit_explicit (by omega)
        (mul_ne_zero (pow_ne_zero i (by positivity)) ht) (scaled_step hs ha i)

theorem block_deficit (hb : 2≤b) (ht : t≠0) (hs : Step A (C*e) t)
    (ha : Action A e (b:ℂ)) (m : ℕ) :
    (∑ x∈A, max ((m:ℝ)*log b - block A b m t x) 0) ≤
      (m:ℝ)*b*((C+2*m:ℕ):ℝ)*e := by
  refine (block_loss hb ht hs ha m).trans ?_
  calc
    _ ≤ ∑ _i∈range m, (b:ℝ) * (((C+2*m)*e : ℕ):ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      apply mul_le_mul (Nat.cast_le.mpr (by omega)) _ (by positivity) (by positivity)
      exact Nat.cast_le.mpr (Nat.mul_le_mul_right e (by omega))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul];ring

end Directions.Critical.ComplexGap.Mixed
