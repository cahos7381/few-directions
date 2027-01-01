/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapEffectiveWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Effective lower bound for the order of the real extremal function. -/

open ComplexGap.Effective

variable {P : Finset ℂ} {x y : ℂ} {k r e : ℕ}

theorem near_logarithmic (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x≠y)
    (hk : (sectionLine P x y).card=k) (hr : P.card-k=r)
    (he : (lines P).card≤k+e+1) (h : ¬Pattern P x y) :
    let z := LogCost k r
    (k:ℝ) * correction z ^ 3 ≤ (40 * 2^42) * e * z := by
  intro z
  have hz : 1≤z := cost_one k r
  let a := ComplexGap.Effective.base z
  let t := 4*(ComplexGap.budget a*z)
  have ha : 1<a := base_gt hz
  have h₀ : 1≤t := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (ComplexGap.budget_lower ha) hz)
  let d := ⌊t⌋₊
  have hd : 1≤d := Nat.le_floor (by simpa)
  have hd' : (d:ℝ)≤t := Nat.floor_le (zero_le_one.trans h₀)
  obtain ⟨h₁,_,q,hq,hu⟩ := word_obstruction hp hx hy hn hk hr he h
  have hl : k ≤ 10*e*d := by
    by_contra! hh
    have hv : a^d * r ≤ 6*(k:ℝ)+2*r := by
      apply (mul_le_mul_of_nonneg_right (effective_test hq hz hd hd')
        (show 0≤(r:ℝ) by positivity)).trans
      exact_mod_cast hu d hh
    have hw := (estimate_length ha (by omega) hv).trans
      (mul_le_mul_of_nonneg_right (logConstant_bound ha) (zero_le_one.trans hz))
    have ht : 10*((d:ℝ)+1) ≤ 10*t := by
      unfold t
      convert hw using 1
      ring
    linarith [show t < (d:ℝ)+1 from Nat.lt_floor_add_one _]
  have := correct_pos hz
  calc
    _ ≤ (10*e*(d:ℝ))*correction z^3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    _ ≤ (10*e*t)*correction z^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by positivity)) (by positivity)
    _ = (ComplexGap.budget a * correction z ^ 3) * (40*e*z) := by unfold t;ring
    _ ≤ 2^42 * (40*e*z) := mul_le_mul_of_nonneg_right (budget_bound hz) (by positivity)
    _ = _ := by ring

theorem unconditional_minimum (hk : 2≤k) (hr : 3≤r) :
    let z := LogCost k r
    let L := 1+Real.log z
    ((max k r:ℕ):ℝ) * ((1+Real.log L)/L)^3 ≤
      (40 * 2^42) * minimum k r * z ∧
    (minimum k r:ℝ) * z ≤ 8 * (max k r:ℕ) := by
  intro z L
  refine ⟨?_,minimum_upper hk hr⟩
  obtain ⟨P,x,y,hp,hx,hy,hn,hs,hk',hr',he⟩ := realized hk hr
  have hl := near_logarithmic hp hx hy hn hk' (r:=r) (e:=minimum k r)
    (by omega) (by omega) hs
  by_cases h : r≤k
  · rw [max_eq_left h]
    exact hl
  rw [max_eq_right (by omega)]
  have hz : 1≤z := cost_one k r
  have hv := pow_le_one₀ (correct_pos hz).le (correct_small hz) (n:=3)
  calc
    _ ≤ (r:ℝ) := mul_le_of_le_one_right (by positivity) hv
    _ ≤ 3 * (minimum k r:ℝ) := by exact_mod_cast minimum_external hk hr
    _ ≤ (40 * 2^42) * (minimum k r:ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hz

end Boundary

end Directions.Critical
