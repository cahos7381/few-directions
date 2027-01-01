/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.GSSeparation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

private theorem packing {A : Finset ℝ} {r s t : ℝ}
    (hr : 0<r) (hs : 0≤s) (ht : 0≤t)
    (h : ∀ x∈A, ∀ y∈A, x≠y → r ≤ |x-y| * s)
    (hd : ∀ x∈A, ∀ y∈A, |x-y| ≤ t*r) :
    (A.card:ℝ) ≤ 1+t*s := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · rw [card_empty,Nat.cast_zero];positivity
  let k := A.card-1
  have hk : k+1=A.card := Nat.sub_add_cancel (card_pos.mpr ha)
  have hu : (∑ _i ∈ range k, r) ≤ ∑ i ∈ range k, (value A (i+1)-value A i)*s := by
    apply sum_le_sum
    intro i hi
    have hi' : i+1<A.card := by have := mem_range.mp hi;omega
    have hh := value_lt (Nat.lt_succ_self i) hi'
    have he := h _ (value_mem hi') _ (value_mem ((Nat.lt_succ_self i).trans hi')) hh.ne'
    rwa [abs_of_pos (sub_pos.mpr hh)] at he
  rw [sum_const,card_range,nsmul_eq_mul,←sum_mul,sum_range_sub] at hu
  have he := hd _ (value_mem (show k<A.card by omega)) _ (value_mem (card_pos.mpr ha))
  have hl := mul_le_mul_of_nonneg_right ((le_abs_self _).trans he) hs
  have hm : (k:ℝ) ≤ t*s := le_of_mul_le_mul_right (by
    calc
      _ ≤ _ := hu.trans hl
      _ = _ := by ring) hr
  rw [←hk,Nat.cast_add,Nat.cast_one]
  linarith

/-- Number of distinct digit sums at a real algebraic integer, with
arbitrary integer alphabet size and arbitrary word length. -/
theorem digits_bound_all (q : ℝ) (hi : IsIntegral ℤ q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤ 1 + ((n:ℝ)*H)^((minpoly ℤ q).natDegree) * mass q ^ n := by
  have hh := mass_positive hi
  let t := (n:ℝ)*H
  let s := t^((minpoly ℤ q).natDegree-1) * mass q ^ n
  let r := (max 1 |q|)^n
  have hr : 0<r := pow_pos (zero_lt_one.trans_le (le_max_left ..)) _
  have hp : 0≤t := by unfold t;positivity
  have hs : 0≤s := by unfold s;positivity
  have hd : t*s=((n:ℝ)*H)^(minpoly ℤ q).natDegree * mass q^n := by
    unfold s t
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (degree_pos hi)]
  rw [←hd]
  apply packing hr hs hp _ (fun _ hx _ hy => diameter_max hi hx hy)
  intro x hx y hy hxy
  have hu := separation_max hi hx hy hxy
  rw [mul_assoc] at hu
  exact hu

theorem digits_bound (q : ℝ) (_hq : 1 < q) (hi : IsIntegral ℤ q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤ 1 + (2*(n:ℝ)*H)^((minpoly ℤ q).natDegree) * mass q ^ n := by
  apply (digits_bound_all q hi H n).trans
  have ht : 0 ≤ (n:ℝ)*H := by positivity
  have hs : (n:ℝ)*H ≤ 2*n*H := by linarith
  exact add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hs _)
    (pow_nonneg (mass_positive hi).le _)) _


end MeasureGrowth


end Directions.Critical
