/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Laurent.CGBoxPrice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace PowerBox

open Real

def priceConstant (d B : ℕ) : ℝ := 1+2*(2:ℝ)^d*B

theorem priceConstant_pos (d B : ℕ) : 0<priceConstant d B := by unfold priceConstant;positivity

private theorem small_log {x : ℝ} (hx : 1≤x) :
    log (x+1+1) ≤ 2+log x := by
  have hx' : 0<x := by linarith
  have hu := log_le_log (show 0<x+1+1 by linarith) (show x+1+1 ≤ 3*x by linarith)
  rw [log_mul (by norm_num) hx'.ne'] at hu
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]

private theorem log_case {x L : ℝ} {B : ℕ} (hd : 1≤d) (hx : 1≤x) (hl : 1≤L)
    (h : L ≤ 1+B*(x+1)^d*log (x+1+1)) :
    L ≤ priceConstant d B*x^d*(1+log L) := by
  have hx' : 0<x := by linarith
  have hlog := log_nonneg hl
  have hs : 1 ≤ 1+log L := by linarith
  have hu := one_le_pow₀ (n:=d) hx
  have hp : 1 ≤ priceConstant d B := le_add_of_nonneg_right (by positivity)
  by_cases hh : x≤L
  · have ht : log (x+1+1) ≤ 2*(1+log L) := by
      linarith [small_log hx,log_le_log hx' hh]
    have h₁ : x+1 ≤ 2*x := by linarith
    have h₂ : B*(x+1)^d*log (x+1+1) ≤ B*(2*x)^d*(2*(1+log L)) := by
      gcongr
      exact log_nonneg (by linarith)
    apply h.trans
    calc
      _ ≤ x^d*(1+log L)+B*(2*x)^d*(2*(1+log L)) :=
        add_le_add (one_le_mul_of_one_le_of_one_le hu hs) h₂
      _ = _ := by unfold priceConstant;rw [mul_pow];ring
  have hz := le_self_pow₀ hx (by omega : d≠0)
  exact ((le_of_not_ge hh).trans hz).trans
    ((le_mul_of_one_le_left (by positivity) hp).trans
      (le_mul_of_one_le_right (by have := priceConstant_pos d B;positivity) hs))

theorem logarithm {B : ℕ} (hd : 1≤d) (hn : 0<n) (h : k < price d B (n+1)) :
    1+log (1+k:ℝ) ≤
      priceConstant d B*(n:ℝ)^d*(1+log (1+log (1+k:ℝ))) := by
  have hk : 1+(k:ℝ) ≤ ((n:ℝ)+1+1)^(B*(n+1)^d) := by
    exact_mod_cast (show 1+k ≤ (n+1+1)^(B*(n+1)^d) by
      rw [add_comm 1]
      exact h)
  have hl := log_le_log (by positivity : 0 < 1+(k:ℝ)) hk
  rw [log_pow] at hl
  push_cast at hl
  exact log_case hd (by exact_mod_cast hn : (1:ℝ)≤n)
    (le_add_of_nonneg_right (log_nonneg (by simp))) (add_le_add_right hl _)

theorem transfer {B e r : ℕ} (hd : 1≤d) (hn : 0<n)
    (h : k < price d B (n+1)) (he : n*e≤r*k) :
    (e:ℝ)^d*(1+log (1+k:ℝ)) ≤
      (priceConstant d B*(r:ℝ)^d)*(k:ℝ)^d*(1+log (1+log (1+k:ℝ))) := by
  let V := 1+log (1+log (1+k:ℝ))
  have hl : 0≤V :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (log_nonneg (by simp))))
  have hp := priceConstant_pos d B
  have hc : (n:ℝ)*e ≤ (r:ℝ)*k := by exact_mod_cast he
  calc
    _ ≤ (e:ℝ)^d*(priceConstant d B*(n:ℝ)^d*V) :=
      mul_le_mul_of_nonneg_left (logarithm hd hn h) (by positivity)
    _ = priceConstant d B*((n:ℝ)*e)^d*V := by rw [mul_pow];ring
    _ ≤ priceConstant d B*((r:ℝ)*k)^d*V := by gcongr
    _ = _ := by unfold V;rw [mul_pow];ring

end PowerBox

end ComplexGap


end Directions.Critical
