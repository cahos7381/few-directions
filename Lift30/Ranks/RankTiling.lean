/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankGrowth

/-!
# Tiling arbitrary intervals with short segments of high average rise
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

def leap (u : ℤ → ℝ) (a b : ℝ) (N : ℕ) (i : ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ a*m+b ≤ u (i+m)-u i

variable {u : ℤ → ℝ} {a b : ℝ} {N : ℕ} {i : ℤ}

theorem leap.rate (h : leap u 0 1 N i) :
    leap u (1/((N:ℝ)+1)) 0 N i := by
  obtain ⟨m,hm,hM,h⟩ := h
  refine ⟨m,hm,hM,?_⟩
  rw [zero_mul,zero_add] at h
  rw [add_zero,div_mul_eq_mul_div,one_mul]
  apply le_trans _ h
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact (Nat.cast_le.mpr hM).trans (le_add_of_nonneg_right zero_le_one)

theorem tile (hu : Monotone u) (ha : 0 ≤ a) (N n : ℕ) (i : ℤ) (B : Finset ℤ)
    (hb : ∀ k, i ≤ k → k < i+n → k ∉ B → leap u a 0 N k) :
    a*n ≤ u (i+n)-u i + a*(N+(B.card:ℝ)) := by
  induction n using Nat.strong_induction_on generalizing i B with
  | ind n ih =>
    by_cases hn : n ≤ N
    · have hk := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ N by exact_mod_cast hn) ha
      have hh := mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) B.card)
      linarith only [hk,hh,hu (show i ≤ i+n by omega)]
    have hpos : 0 < n := by omega
    by_cases hi : i ∈ B
    · have he := ih (n-1) (by omega) (i+1) (B.erase i) (by
        intro k hl hr he
        exact hb k (by omega) (by omega) (fun hk =>
          he (mem_erase.mpr ⟨by omega,hk⟩)))
      have hc : ((B.erase i).card:ℝ)+1 = B.card := by
        exact_mod_cast card_erase_add_one hi
      rw [show i+1+((n-1:ℕ):ℤ) = i+n by omega,Nat.cast_sub hpos,Nat.cast_one] at he
      rw [← hc]
      linarith only [he,hu (show i ≤ i+1 by omega)]
    obtain ⟨m,hm,hM,h⟩ := hb i le_rfl (by omega) hi
    have he := ih (n-m) (by omega) (i+m) B (by
      intro k hl hr he
      exact hb k (by omega) (by omega) he)
    rw [show i+m+((n-m:ℕ):ℤ) = i+n by omega,Nat.cast_sub (show m ≤ n by omega)] at he
    linarith only [h,he]

def avg (u : ℤ → ℝ) (n : ℕ) := (u n-u 0)/(n:ℝ)

def Low (u : ℤ → ℝ) (b : ℝ) : Prop :=
  (∀ᶠ n in atTop, b < avg u n) ∧ ∀ᶠ n in atTop, b < avg (turn u) n

theorem Low.rev (h : Low u b) : Low (turn u) b := by
  refine ⟨h.2,?_⟩
  simpa only [avg,turn,neg_neg] using h.1

theorem tile_interval (hu : Monotone u) (ha : 0 ≤ a) (N n : ℕ) (B : Finset ℤ)
    (hb : ∀ k ∈ Tail.axis n, k ∉ B → leap u a 0 N k)
    (ht : a*(N+(B.card:ℝ)) < (a-b)*n) (hn : 0 < n) :
    b < avg u n ∧ b < avg (turn u) n := by
  have hpn : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ := tile hu ha N n 0 B (fun k hl hr => hb k (mem_Icc.mpr (by omega)))
  have h₂ := tile hu ha N n (-(n:ℤ)) B (fun k hl hr => hb k (mem_Icc.mpr (by omega)))
  rw [zero_add] at h₁
  rw [neg_add_cancel] at h₂
  simp only [avg,turn,neg_zero,lt_div_iff₀ hpn]
  constructor <;> linarith only [h₁,h₂,ht]

end Directions.BandGap.Lift.Rank
