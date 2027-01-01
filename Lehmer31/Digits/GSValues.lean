/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.GSNorm

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

open IntermediateField

private theorem nat_gap {i j : ℕ} (hi : i<H) (hj : j<H) :
    ‖(i:ℂ)-(j:ℂ)‖ ≤ (H:ℝ) := by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hu : (i:ℝ)<H := by exact_mod_cast hi
  have hv : (j:ℝ)<H := by exact_mod_cast hj
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) i),(Nat.cast_nonneg (α:=ℝ) j)]

/-- Lift a real difference of two digit sums to the simple number field,
with simultaneous estimates in every complex embedding. -/
theorem difference_lift (hi : IsIntegral ℤ q) (hx : x∈digits H q n) (hy : y∈digits H q n) :
    ∃ z : ℚ⟮q⟯, algebraMap ℚ⟮q⟯ ℝ z=x-y ∧ IsIntegral ℤ z ∧
      ∀ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (n:ℝ)*H*(max 1 ‖σ (AdjoinSimple.gen ℚ q)‖)^n := by
  let α := AdjoinSimple.gen ℚ q
  have hα : algebraMap ℚ⟮q⟯ ℝ α=q := AdjoinSimple.algebraMap_gen ..
  have hint : IsIntegral ℤ α := (isIntegral_algebraMap_iff (B:=ℝ)).mp (by rwa [hα])
  induction n generalizing x y with
  | zero =>
    rw [digits,mem_singleton] at hx hy
    exact ⟨0,by simp [hx,hy],isIntegral_zero,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,u,hu,rfl⟩ := digit_mem.mp hx
    obtain ⟨j,hj,v,hv,rfl⟩ := digit_mem.mp hy
    obtain ⟨z,hz,hz',hb⟩ := ih hu hv
    refine ⟨(i:ℚ⟮q⟯)-j+α*z,?_,((isIntegral_natCast i).sub (isIntegral_natCast j)).add
      (hint.mul hz'),?_⟩
    · rw [map_add,map_sub,map_mul,map_natCast,map_natCast,hα,hz]
      ring
    intro σ
    rw [map_add,map_sub,map_mul,map_natCast,map_natCast]
    let t := max 1 ‖σ α‖
    have ht : 1≤t := le_max_left ..
    have hd : ‖σ α‖≤t := le_max_right ..
    have hh : (H:ℝ) ≤ H*t^(n+1) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
    calc
      _ ≤ ‖(i:ℂ)-(j:ℂ)‖+‖σ α*σ z‖ := norm_add_le ..
      _ ≤ H*t^(n+1)+t*((n:ℝ)*H*t^n) := by
        rw [norm_mul]
        exact add_le_add ((nat_gap hi hj).trans hh)
          (mul_le_mul hd (hb σ) (norm_nonneg _) (zero_le_one.trans ht))
      _ = _ := by
        change _ = (↑(n+1):ℝ)*H*t^(n+1)
        push_cast
        ring

/-- The diameter estimate is independent of algebraicity. -/
theorem diameter (hq : 1≤q) (hx : x∈digits H q n) (hy : y∈digits H q n) :
    x-y ≤ (n:ℝ)*H*q^n := by
  induction n generalizing x y with
  | zero =>
    rw [digits,mem_singleton] at hx hy
    simp [hx,hy]
  | succ n ih =>
    obtain ⟨i,hi,u,hu,rfl⟩ := digit_mem.mp hx
    obtain ⟨j,_,v,hv,rfl⟩ := digit_mem.mp hy
    have hh : (H:ℝ) ≤ H*q^(n+1) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)
    have ht := mul_le_mul_of_nonneg_left (ih hu hv) (zero_le_one.trans hq)
    have hi' : (i:ℝ)<H := by exact_mod_cast hi
    push_cast
    rw [pow_succ] at hh ⊢
    linarith [(Nat.cast_nonneg (α:=ℝ) j)]


end MeasureGrowth


end Directions.Critical
