/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Upper.CGTwoFinite
public import Profile31.Any.CGAnyRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The polynomial cost of extra digits leaves the Mahler coefficient unchanged. -/

namespace ComplexGap

namespace Two

open Fill Real Polynomial

variable {S : Finset Chart} {q : ℂ} {n d k : ℕ} {v : Fin d → ℂ} {P : ℤ[X]} {ε : ℝ}

def M (P : ℤ[X]) := (P.map (algebraMap ℤ ℂ)).mahlerMeasure

theorem M_one (hp : P≠0) : 1≤M P := by
  rw [M,algebraMap_int_eq]
  exact one_le_mahlerMeasure_of_ne_zero hp

namespace Data

variable (D : Data S q v)

def coeff (D : Data S q v) (P : ℤ[X]) : ℝ :=
  3+d*(10+P.natDegree*(3+2*D.C)+D.C*log (M P))

theorem coeff_nonneg (hp : P≠0) : 0≤D.coeff P := by
  have := log_nonneg (M_one hp)
  unfold coeff
  positivity

theorem logs (hp : P≠0) (hz : aeval q P=0) (hn : 1≤n) (hk : 2≤k)
    (hu : k < (n+1)^3*D.cap (n+1) ((n+1)^2)) :
    log k ≤ D.coeff P*(1+log n)+((n:ℝ)+1)*(d*log (M P)) := by
  let m := n+1
  let C := D.C
  let T := (((m:ℝ)+C)*(C*m^2))^P.natDegree*(M P)^(m+C)
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by unfold m;omega)
  have hc : 1 ≤ (C:ℝ) := by exact_mod_cast (show 1 ≤ C from (Nat.le_succ 1).trans D.hc)
  have hM := M_one hp
  have hM' : 0<M P := zero_lt_one.trans_le hM
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hm))))
    (one_le_pow₀ hM)
  have hv : ((digits (C*m^2) q (m+C)).card:ℝ) ≤ 10*T := by
    have h := digits_upper_mahler hp hz (C*m^2) (m+C)
    push_cast at h
    rw [mul_assoc 8] at h
    change _ ≤ 2+8*T at h
    linarith only [h,hT]
  have hsize : (k:ℝ) ≤ (m:ℝ)^3*(10*T)^d := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hv d)
      (by positivity))
    exact_mod_cast hu.le
  have hlog := log_le_log (by positivity) hsize
  have h₁ : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have h₂ : 0 < (C:ℝ) := zero_lt_one.trans_le hc
  have h₃ : 0 < T := zero_lt_one.trans_le hT
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by norm_num) h₃.ne'] at hlog
  unfold T at hlog
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at hlog
  push_cast at hlog
  let X := 1+log n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ X := le_add_of_nonneg_right (log_nonneg hn')
  have hm' : log m ≤ X := by simpa only [m,Nat.cast_add,Nat.cast_one] using one_log hn'
  have hc' : log C ≤ (C:ℝ)*X :=
    (log_le_self h₂.le).trans (le_mul_of_one_le_right h₂.le hx)
  have hb : log ((m:ℝ)+C) ≤ (1+C)*X := by
    have hy := log_le_log (show 0<(m:ℝ)+C by positivity)
      (show (m:ℝ)+C ≤ m*(1+C) by nlinarith)
    rw [log_mul h₁.ne' (by positivity)] at hy
    have ht := log_le_sub_one_of_pos (show 0<1+(C:ℝ) by positivity)
    linarith only [hy,ht,hm',le_mul_of_one_le_right h₂.le hx]
  have hs : log 10+(P.natDegree:ℝ)*(log ((m:ℝ)+C)+(log C+2*log m))+
      ((m:ℝ)+C)*log (M P) ≤
      (10+P.natDegree*(3+2*C)+C*log (M P))*X+(m:ℝ)*log (M P) := by
    have hh : log ((m:ℝ)+C)+(log C+2*log m) ≤ (3+2*C)*X := by
      linarith only [hb,hc',hm']
    have he := le_mul_of_one_le_right (mul_nonneg h₂.le (log_nonneg hM)) hx
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg P.natDegree),
      log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num),hx,he]
  apply hlog.trans
  rw [show (n:ℝ)+1=(m:ℝ) by simp [m]]
  unfold coeff
  change _ ≤ (3+d*(10+P.natDegree*(3+2*C)+C*log (M P)))*X+(m:ℝ)*(d*log (M P))
  linarith only [hm',mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)]

include D in
theorem mahler (hq : q≠0) (hs : Left S q) (hp : P≠0) (hz : aeval q P=0)
    (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ)*log k ≤ (k:ℝ)*((d:ℝ)*log (M P)+ε) := by
  let a := D.coeff P
  let b := (d:ℝ)*log (M P)
  let c := (2:ℝ)*S.card+S.card*(W.card+1)
  let V := fun i : ℕ => D.cap i (max 1 (i^2))
  have hV : ∀ i, 1≤V i := fun i => D.cap_pos _ (le_max_left ..)
  have ha : 0≤a := D.coeff_nonneg hp
  have hb : 0≤b := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (M_one hp))
  have hc : 0≤c := by unfold c;positivity
  have hε := err_small (a+b+c*(a+2*b)) (show 0≤a+2*b by positivity) he
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop W.card,eventually_ge_atTop (V 1),hε]
    with k hk hw hu hh
  obtain ⟨n,hn,hSize,hnext⟩ := maximal V hV hk hu
  unfold V at hSize hnext
  rw [max_eq_right (one_le_pow₀ hn)] at hSize
  rw [max_eq_right (one_le_pow₀ (show 1≤n+1 by omega))] at hnext
  obtain ⟨A,hA,hcard,hcost⟩ := D.estimate hq hs hn (one_le_pow₀ hn) hw hSize
  have hlog : 0≤log k := log_nonneg (by exact_mod_cast (show 1≤k by omega))
  have hbn : b ≤ b*(1+log n) := le_mul_of_one_le_right hb
    (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn)))
  obtain ⟨h₁,h₂⟩ := AnyFill.growth_control hn ha hb hc hbn (D.logs hp hz hn hk hnext)
  have hcost' : ((joint S A).card:ℝ) ≤ (k:ℝ)*(1/n+c/(n:ℝ)^2) := by
    rw [Nat.cast_pow] at hcost
    unfold c
    rw [add_div,←add_assoc]
    exact hcost
  refine ⟨A,hA,hcard,?_⟩
  apply (mul_le_mul_of_nonneg_right hcost' hlog).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_right (hh n h₁) _)) (by positivity)

end Data

end Two

end ComplexGap

end Directions.Critical
