module

public import Directions.Classification.Escape28Slice
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Explicit cutoffs for the two-level ladder

For every fixed p, the inner windows dominate exp(-n^(1/p)) after squaring.
All error bounds are finite and the parameters are fixed before n grows.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P D : Finset ℂ} {C L M H R a b w p : ℕ} {x : ℝ}

theorem many_windows (hw : 16 ≤ w) : 8*(w^2+1) ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ w hw ih =>
    rw [pow_succ 2 w]
    nlinarith

theorem growth_unit (ha : 0 < a) : 2 ≤ (1+(a:ℝ)⁻¹)^a := by
  have hz : 0 < (a:ℝ) := by positivity
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ (a:ℝ)⁻¹ by linarith [inv_pos.mpr hz]) a
  rw [mul_inv_cancel₀ hz.ne'] at h
  linarith

theorem count_directions (hm : D.card ≤ 2*P.card) (ha : 0 < a)
    (hn : P.card < (2^(2*p*w))^(H+1)) :
    (D.card : ℝ) ≤ (1+(a:ℝ)⁻¹)^(a*(2*p*w*(H+1)+1)) := by
  rw [pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (growth_unit ha) _)
  have hh : D.card ≤ 2^(2*p*w*(H+1)+1) := by
    rw [pow_succ,pow_mul,mul_comm]
    exact hm.trans (Nat.mul_le_mul_left 2 hn.le)
  exact_mod_cast hh

theorem pay (hm : D.card ≤ 2*P.card) (ha : 0 < a) (hp : 0 < p)
    (hw : 20*a^2*p ≤ w) (hh : 2*a*(L+1) ≤ H) :
    a*(D.card*(a*(2*p*w*(H+1)+1)) + w^2*(P.card*(L+1))) ≤ H*w^2*P.card := by
  have hh' : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  have he : 2*p*w*(H+1)+1 ≤ 5*p*w*H := by
    have h₁ := Nat.mul_le_mul_left (p*w) (show 1 ≤ H from hh')
    have h₂ : 1 ≤ p*w := Nat.mul_pos hp hw'
    linarith
  have h₁ := Nat.mul_le_mul_left a (Nat.mul_le_mul hm (Nat.mul_le_mul_left a he))
  have h₂ := Nat.mul_le_mul_right (w*H*P.card) hw
  have h₃ := Nat.mul_le_mul_right (w^2*P.card) hh
  linarith only [h₁,h₂,h₃]

theorem bottom (hw : 1 ≤ w) (hp : 0 < p) (hc : C ≤ H)
    (hn : (2^(2*p*w))^H ≤ P.card) (hx : 0 ≤ x) (hx' : (P.card:ℝ) ≤ x^p) :
    Real.exp (-x) ≤ level (Real.exp (-(C:ℝ))) (2^w) H := by
  have h₁ : C ≤ (2^w)^H := by
    rw [← pow_mul]
    exact hc.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left H hw)))
  have h₂ : (C*(2^w)^H)^p ≤ P.card := by
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h₁) p)
    rw [← sq,← pow_mul,← pow_mul,← pow_mul]
    rw [← pow_mul] at hn
    exact le_trans (le_of_eq (congrArg (fun z : ℕ => (2:ℕ)^z)
      (show w*(H*(2*p)) = 2*p*w*H by ring))) hn
  have h₃ : (C:ℝ) * ((2:ℕ)^w : ℕ)^H ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) hx hp.ne').mp
    refine le_trans ?_ hx'
    exact_mod_cast h₂
  unfold level
  rw [← Real.exp_natCast_mul,Real.exp_le_exp,Nat.cast_pow]
  linarith

def width (a p : ℕ) := 20*a^2*p + 16

def scaleLimit (a p L C : ℕ) := (2^(2*p*width a p))^(C+2*a*(L+1))

theorem isolate (hm : D.card ≤ 2*P.card) (ha : 0 < a) (hp : 0 < p)
    (hn : scaleLimit a p L C ≤ P.card) (hx : 0 ≤ x) (hx' : (P.card:ℝ) ≤ x^p) :
    ∃ q t, Slice P D a L (Real.exp (-(C:ℝ))) (Real.exp (-x)) q t := by
  let w := width a p
  have hw : 16 ≤ w := Nat.le_add_left _ _
  have hw' : 20*a^2*p ≤ w := Nat.le_add_right _ _
  let B := 2^(2*p*w)
  let H := Nat.log B P.card
  have hw₀ : 0 < w := by omega
  have hb : 1 < B := one_lt_pow₀ (by decide) (by positivity)
  have hH : C+2*a*(L+1) ≤ H := Nat.le_log_of_pow_le hb hn
  have hn' : 0 < P.card := lt_of_lt_of_le (by unfold scaleLimit; positivity) hn
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hu := Real.exp_le_one_iff.mpr (show -(C:ℝ) ≤ 0 by simp)
  exact slice P D (Real.exp_pos _) hu (many_windows hw) ha
    (count_directions (w := w) (p := p) hm ha (Nat.lt_pow_succ_log_self hb _))
    hH' (by positivity) (pay hm ha hp hw' (by omega))
    (bottom (by omega) hp (by omega) (Nat.pow_log_le_self B hn'.ne') hx hx')

end Directions.BandGap.Escape28
