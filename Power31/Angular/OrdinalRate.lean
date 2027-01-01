/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.RowDegree

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {M N a n i j u : ℕ} {K : ℝ} {t : ℕ → ℕ} {w : ℕ → ℝ}
  {α : Type*} {X : Finset α} {z : ℕ → α}

theorem RegularAt.log_bound (hu : RegularAt M (toll N t w) K u)
    (hv : a+n ≤ M) (hi : u ∈ bar a n) :
    ∑ i ∈ bar a n, Real.log (w i) ≤ K*n := by
  refine le_trans ?_ (hu a n hv hi)
  apply sum_le_sum
  intro i _
  unfold toll
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

theorem RegularAt.rank_count (hu : RegularAt M (toll N t w) K u)
    (hz : Marks M X z) (h : Dominates M t w z) (ht : Monotone t)
    (hc : X.card ≤ N) (hv : a+n ≤ M) (hi : u ∈ bar a n) :
    (n:ℝ) ≤ Real.exp K * N * span t a n := by
  have hn : 0 < n := by have := mem_bar.mp hi; omega
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd : (0:ℝ) < span t a n := Nat.cast_pos.mpr (span_pos ..)
  have hx := hz.pos (by omega)
  have hs : 0 < (span t a n : ℝ) * X.card / n := by positivity
  have hh : -K ≤ Real.log ((span t a n : ℝ) * X.card / n) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hz.potential_nonneg hv hn,hz.potential_bound h ht hv hn,hu.log_bound hv hi]
  rw [Real.le_log_iff_exp_le hs,Real.exp_neg,←one_div,div_le_div_iff₀ (by positivity) hp] at hh
  have ho := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc)
    (show 0 ≤ Real.exp K * span t a n by positivity)
  linarith only [hh,ho]

theorem RegularAt.ordinal_count (hu : RegularAt M (toll N t w) K u)
    (h : Dominates M t w z) (ht : Monotone t)
    (hv : a+n+1 ≤ M) (hi : u ∈ bar a (n+1)) :
    (N:ℝ) * (↑(t (a+n) - t a) : ℝ) ≤ K*(n+1:ℝ) := by
  have hh : ∀ i ∈ bar a (n+1), N * (gap t i : ℝ) ≤ toll N t w i := by
    intro i h'
    have hl := Real.log_nonneg (h.one (bar_sub (by omega : a+(n+1) ≤ M) h'))
    unfold toll
    linarith only [hl]
  have hs := (sum_le_sum hh).trans (hu a (n+1) (by omega) hi)
  rw [←mul_sum,Nat.cast_succ,←Nat.cast_sum,gap_sum ht] at hs
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.sub_le_sub_right (ht (by omega : a+n ≤ a+(n+1))) (t a))) (Nat.cast_nonneg N)) hs

/-- A single ordinal constant works in both directions, at all intervals
containing the chosen rank. Empty ambient labels and ties are allowed. -/
structure Comparable (M N A : ℕ) (t : ℕ → ℕ) (u : ℕ) : Prop where
  upper : ∀ i j, i ≤ u → u ≤ j → j < M →
    j - i + 1 ≤ A*N*(t j - t i + 1)
  lower : ∀ i j, i ≤ u → u ≤ j → j < M →
    N*(t j - t i) ≤ A*(j - i + 1)

theorem RegularAt.comparable {A : ℕ} (hu : RegularAt M (toll N t w) K u)
    (hz : Marks M X z) (h : Dominates M t w z) (ht : Monotone t)
    (hc : X.card ≤ N) (ha : Real.exp K ≤ A) : Comparable M N A t u := by
  constructor
  · intro i j hi hj hv
    have he := hu.rank_count hz h ht hc (a:=i) (n:=j-i+1) (by omega)
      (mem_bar.mpr ⟨hi,by omega⟩)
    rw [span,show i+(j-i+1)-1=j by omega] at he
    have hh := he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N)) (Nat.cast_nonneg _))
    exact_mod_cast hh
  intro i j hi hj hv
  have he := hu.ordinal_count h ht (a:=i) (n:=j-i) (by omega)
    (mem_bar.mpr ⟨hi,by omega⟩)
  rw [show i+(j-i)=j by omega] at he
  have hl : K ≤ A := by linarith only [Real.add_one_le_exp K,ha]
  have hh := he.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  exact_mod_cast hh

end Directions.BandGap.Lift.Polar
