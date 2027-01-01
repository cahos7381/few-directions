/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Any.CGAnyPrice
public import Profile31.Any.CGAnyClosed
public import Profile31.Any.CGAnyLog

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Uniform and fixed-polynomial upper bounds for every nonzero complex multiplier. -/

namespace ComplexGap

open Real Polynomial

variable {P : ℤ[X]} {q : ℂ} {ε : ℝ}

theorem mismatch_upper_mahler_nonzero (hq : q≠0) (hp : P ≠ 0)
    (hz : aeval q P=0) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) := by
  filter_upwards [AnyFill.mahler hq hp hz he 1 2] with k h
  obtain ⟨A,hA,hk,hb⟩ := h {0,1} (by simp)
  rw [AnyFill.price_one] at hb
  exact ⟨A,hA (by simp),hA (by simp),hk,hb⟩

theorem triangle_upper_mahler_nonzero (hq : q≠0) (hp : P ≠ 0) (hz : aeval q P=0) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) := by
  filter_upwards [mismatch_upper_mahler_nonzero hq hp hz he] with k h
  obtain ⟨A,h₀,h₁,ha,hc⟩ := h
  have hl : 0 ≤ 1+log (1+k:ℝ) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (by positivity)))
  exact ⟨A,h₀,h₁,ha,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triangle_price_any hq h₀)) hl).trans hc⟩

theorem mismatch_upper_sharp_nonzero (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*log k ≤
          (k:ℝ)*(log (log k)+1+ε) := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [AnyFill.universal (g:=1) (by decide) he,
    ht.eventually (eventually_ge_atTop 2)] with k h hl q hq
  have hw : ({0,1}:Finset ℂ).card≤⌈((1:ℕ):ℝ)*log k⌉₊ := by
    simp only [card_pair zero_ne_one,Nat.cast_one,one_mul]
    exact_mod_cast (show (2:ℝ)≤⌈log k⌉₊ from hl.trans (Nat.le_ceil _))
  obtain ⟨A,hA,hk,hb⟩ := h q hq {0,1} hw
  rw [AnyFill.price_one,Nat.cast_one,Real.log_one,add_zero] at hb
  exact ⟨A,hA (by simp),hA (by simp),hk,hb⟩

theorem triangle_upper_sharp_nonzero (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*log k ≤ (k:ℝ)*(log (log k)+1+ε) := by
  filter_upwards [eventually_ge_atTop 1,mismatch_upper_sharp_nonzero he] with k hk h q hq
  obtain ⟨A,h₀,h₁,ha,hc⟩ := h q hq
  have hl : 0 ≤ log k := log_nonneg (by exact_mod_cast hk)
  exact ⟨A,h₀,h₁,ha,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triangle_price_any hq h₀)) hl).trans hc⟩

theorem mismatch_upper_mahler_any (hq : q≠0) (_hi : Infinite q) (hp : P ≠ 0)
    (hz : aeval q P=0) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) :=
  mismatch_upper_mahler_nonzero hq hp hz he

theorem triangle_upper_mahler_any (hq : q≠0) (_hi : Infinite q) (hp : P ≠ 0) (hz : aeval q P=0) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) :=
  triangle_upper_mahler_nonzero hq hp hz he

theorem mismatch_upper_sharp_any (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 → Infinite q →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*log k ≤
          (k:ℝ)*(log (log k)+1+ε) :=
  (mismatch_upper_sharp_nonzero he).mono fun _ h q hq _ => h q hq

theorem triangle_upper_sharp_any (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 → Infinite q →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*log k ≤ (k:ℝ)*(log (log k)+1+ε) :=
  (triangle_upper_sharp_nonzero he).mono fun _ h q hq _ => h q hq

end ComplexGap

end Directions.Critical
