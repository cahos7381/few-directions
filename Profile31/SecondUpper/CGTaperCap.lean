/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Taper

/-! Two elementary factorial bounds suffice for the block size.
The coefficient minus one in the main term will offset the extra
boundary price. -/

open Real

variable {s n k : ℕ} {x : ℝ}

theorem log_step (hx : 0<x) :
    x*(log (x+1)-log x) ≤ 1 ∧ 1 ≤ (x+1)*(log (x+1)-log x) := by
  have hy : 0<x+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div hy.ne' hx.ne'] at h₁
  rw [log_div hx.ne' hy.ne'] at h₂
  field_simp at h₁ h₂
  constructor <;> linarith

theorem factorial (hn : 1≤n) :
    let y := (n:ℝ)
    y*(log y-1) ≤ log n.factorial ∧
      log n.factorial ≤ y*(log y-1)+1+log y := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨h₁,h₂⟩ := log_step (x:=(n:ℝ)) (by positivity)
    obtain ⟨hl,hu⟩ := ih
    have hp : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    dsimp only
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      log_mul (by positivity) hp.ne']
    constructor <;> linarith

theorem cap_log (s : ℕ) (hn : 1≤n) :
    let b := log ((n:ℝ)*(s+1))-1
    (n:ℝ)*b ≤ log (cap s n) ∧ log (cap s n) ≤ (n:ℝ)*b+1+log n := by
  obtain ⟨hl,hu⟩ := factorial hn
  dsimp only
  have hp : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [cap,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    log_mul (by positivity) (by positivity),log_mul (by positivity) hp.ne',log_pow]
  constructor <;> linarith

theorem period_cap (hs : 4≤(s:ℝ)) (hn : 1≤n) : n^n ≤ cap s n := by
  have hh := (log_step (show (0:ℝ)<1 by norm_num)).2
  norm_num at hh
  have h : 1 ≤ log ((s:ℝ)+1) := by
    have h₂ := log_le_log (by norm_num : 0<(2:ℝ)^2) (by linarith : (2:ℝ)^2≤s+1)
    rw [log_pow] at h₂
    norm_num at h₂
    linarith
  have hp : 0<(cap s n:ℝ) := by exact_mod_cast cap_pos ..
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,←log_le_log_iff (by positivity) hp,log_pow]
  apply le_trans _ (cap_log s hn).1
  gcongr
  rw [log_mul (by positivity) (by positivity)]
  linarith

theorem sandwich (s : ℕ) (hn : 1≤n) (hk : 2≤k) (h₁ : n^3*cap s n≤k)
    (h₂ : k<(n+1)^3*cap s (n+1)) :
    let b := log ((n:ℝ)*(s+1))-1
    (n:ℝ)*b ≤ log k ∧ log k ≤ (n+1:ℝ)*b+7+4*log n := by
  have hd := (cap_log s hn).1
  have hu := (cap_log s (show 1≤n+1 by omega)).2
  have hp : 0<(cap s n:ℝ) := by exact_mod_cast cap_pos ..
  have hp' : 0<(cap s (n+1):ℝ) := by exact_mod_cast cap_pos ..
  have hk' : 0<(k:ℝ) := by positivity
  constructor
  · apply hd.trans
    apply log_le_log hp
    exact_mod_cast (Nat.le_mul_of_pos_left _ (by positivity : 0<n^3)).trans h₁
  have h₃ : log k ≤ log (((n:ℝ)+1)^3 * cap s (n+1)) :=
    log_le_log hk' (by exact_mod_cast h₂.le)
  rw [log_mul (by positivity) hp'.ne',log_pow] at h₃
  rw [Nat.cast_add,Nat.cast_one,log_mul (by positivity) (by positivity)] at hu
  rw [log_mul (by positivity) (by positivity)]
  have hi : 1≤(n:ℝ) := by exact_mod_cast hn
  have hl := Fill.one_log hi
  have ht := (log_step (show 0<(n:ℝ) by positivity)).1
  norm_num at h₃
  linarith

end Directions.Critical.ComplexGap.Taper
