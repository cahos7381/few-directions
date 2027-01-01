/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpSeed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A uniform logarithmic bound with the sharp coefficient. -/

namespace ComplexGap

namespace MixedSharp

open Wulff
open scoped Topology

variable {d r n b k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x : ℂ}

open Real

def coefficient (d r b : ℕ) : ℝ := r*log b/(d+1).factorial

def envelope (d : ℕ) (a g h t : ℝ) :=
  (a + g/t + h*(log t/t))*t^(d+1)

theorem cap_lower (d r m : ℕ) (hb : 1≤b) (hc : 1≤c) (hn : 1≤n) :
    n≤cap d r b c m n := by
  apply le_trans (Nat.le_self_pow (by decide : 2≠0) n)
  unfold cap
  apply Nat.le_mul_of_pos_left
  positivity

theorem choose_le (t d : ℕ) : (t.choose d:ℝ)≤(t:ℝ)^d/d.factorial := by
  have hp : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [le_div_iff₀ hp,mul_comm]
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose t d).symm.trans_le
    (Nat.descFactorial_le_pow ..)

theorem volume_raw {t : ℕ} (ht : n≤t) (hb : 1≤b) (hc : 1≤c) (hn : 1≤n) :
    log ((t^(d+1)*((c*(n*n))^(r*t.choose d)*b^(r*t.choose (d+1)))*n^2:ℕ):ℝ) ≤
      (coefficient d r b)*(t:ℝ)^(d+1) +
        (t:ℝ)^d*(r*log c+(d+3+2*(r:ℝ))*log t) := by
  have ht' : 1≤(t:ℝ) := by exact_mod_cast (hn.trans ht)
  have hn' : 0<(n:ℝ) := by positivity
  have hc' : 0<(c:ℝ) := by positivity
  have hb' : 0<(b:ℝ) := by positivity
  have ht₀ : 0<(t:ℝ) := zero_lt_one.trans_le ht'
  have hlog : log n≤log t := log_le_log hn' (Nat.cast_le.mpr ht)
  have h₁ : log t≤(t:ℝ)^d*log t :=
    le_mul_of_one_le_left (log_natCast_nonneg _) (one_le_pow₀ ht')
  have h₂ : r*(t.choose d:ℝ)*(log c+(log n+log n)) ≤
      r*(t:ℝ)^d*(log c+(log t+log t)) := by
    have hch : (t.choose d:ℝ)≤(t:ℝ)^d := by exact_mod_cast Nat.choose_le_pow t d
    have h₀ := log_natCast_nonneg c
    have h₃ := log_natCast_nonneg n
    have h₄ := log_natCast_nonneg t
    gcongr
  have h₃ : r*(t.choose (d+1):ℝ)*log b ≤ coefficient d r b*(t:ℝ)^(d+1) := by
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (choose_le t (d+1)) (Nat.cast_nonneg (α:=ℝ) r))
      (log_natCast_nonneg b)
    unfold coefficient
    exact he.trans_eq (by ring)
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  push_cast
  linarith only [h₁,h₂,h₃,hlog,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) d)]

theorem cap_upper (d r m : ℕ) (hb : 1≤b) (hc : 1≤c) (hn : 1≤n) :
    log (cap d r b c m n) ≤ envelope d (coefficient d r b)
      (r*log c) (d+3+2*(r:ℝ)) ((↑(n+(m+1+d):ℕ)):ℝ) := by
  apply (volume_raw (d:=d) (r:=r) (Nat.le_add_right n (m+1+d)) hb hc hn).trans_eq
  let t := n+(m+1+d)
  have ht : (t:ℝ)≠0 := by unfold t;positivity
  unfold envelope
  rw [pow_succ]
  field_simp
  ring

end MixedSharp

end ComplexGap

end Directions.Critical
