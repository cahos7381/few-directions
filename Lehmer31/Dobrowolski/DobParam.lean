/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap

/-! Explicit parameters for the logarithmic mass estimate. All logarithms
are natural. The parameter selection uses the elementary Chebyshev bound. -/

open Real

namespace Param

theorem log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem log_large {k : ℝ} (hk : 16 ≤ k) : 1 ≤ log k := by
  have h := log_le_log (show 0 < (2:ℝ)^2 by norm_num) (show (2:ℝ)^2 ≤ k by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two]

theorem first {x : ℝ} (hx : 1 ≤ x) :
    let y := 1 + log x
    ∃ k : ℕ, 16 ≤ (k:ℝ) ∧ (k:ℝ)*y ≤ 17*x ∧ 8*x ≤ (k:ℝ)*log k := by
  let y := 1 + log x
  have hx' : 0 < x := by linarith
  have hy : 1 ≤ y := le_add_of_nonneg_right (log_nonneg hx)
  have hy' : 0 < y := by linarith
  have hxy : y ≤ x := by unfold y; linarith [log_le_sub_one_of_pos hx']
  let k := ⌈16*x/y⌉₊
  have hlo : 16*x/y ≤ (k:ℝ) := Nat.le_ceil _
  have hk : (16:ℝ) ≤ k := le_trans ((le_div_iff₀ hy').mpr (by linarith)) hlo
  have hlog : y ≤ 2*log k := by
    have hu := log_le_sub_one_of_pos (show 0 < y/2 by positivity)
    rw [log_div hy'.ne' (by norm_num)] at hu
    have hv := log_le_log (show 0 < 16*x/y by positivity) hlo
    rw [log_div (by positivity) hy'.ne',log_mul (by norm_num) hx'.ne'] at hv
    have hw := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 16)
    have hye : y = 1+log x := rfl
    linarith
  have hlo' : 16*x ≤ (k:ℝ)*y := (div_le_iff₀ hy').mp hlo
  have hhi : (k:ℝ) < 16*x/y+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨k,hk,?_,?_⟩
  · change (k:ℝ)*y ≤ 17*x
    have h : (k:ℝ)-1 < 16*x/y := by linarith
    linarith [(lt_div_iff₀ hy').mp h]
  have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k:ℝ) by positivity)
  linarith

theorem second {k r : ℝ} (hk : 16 ≤ k) (hr : 8*r ≤ k*log k) :
    ∃ T : ℕ, k^2+k+r/log 2 ≤ Nat.primeCounting T ∧ (T:ℝ) ≤ 13*k^2*log k := by
  have hk' : 0 < k := by linarith
  have hk2 : 16*k ≤ k^2 := by nlinarith only [mul_le_mul_of_nonneg_right hk hk'.le]
  have hl := log_large hk
  have hl' : 0 < log k := by linarith
  have hlk : log k ≤ k := by linarith [log_le_sub_one_of_pos hk']
  have hu : 1 ≤ k^2*log k := by
    have : k^2 ≤ k^2*log k := le_mul_of_one_le_right (sq_nonneg _) hl
    linarith
  let T := ⌈12*k^2*log k⌉₊
  have hlo : 12*k^2*log k ≤ (T:ℝ) := Nat.le_ceil _
  have hhi : (T:ℝ) ≤ 13*k^2*log k := by
    have h : (T:ℝ) < 12*k^2*log k+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have ht : 4 ≤ T := by exact_mod_cast (show (4:ℝ) ≤ T by linarith)
  have ht' : 0 < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have hlog : log T ≤ 4*log k := by
    have hpow : (T:ℝ) ≤ k^4 := calc
      _ ≤ 13*k^2*log k := hhi
      _ ≤ k*k^2*k := by gcongr; linarith
      _ = _ := by ring
    have he := log_le_log (by positivity) hpow
    rw [log_pow] at he
    norm_num at he
    exact he
  have hr' : r/log 2 ≤ k^2/4 := by
    rw [div_le_iff₀ (show 0 < log 2 by linarith [log_two])]
    have he := mul_le_mul_of_nonneg_left log_two (sq_nonneg k)
    have hh := mul_le_mul_of_nonneg_left hlk hk'.le
    linarith
  refine ⟨T,le_trans ?_ (Chebyshev.pi_ge_of_four_le ht),hhi⟩
  calc
    _ ≤ 3*k^2/2 := by linarith
    _ ≤ (T:ℝ)*log 2/log T := by
      rw [le_div_iff₀ ht']
      have he := mul_le_mul_of_nonneg_left hlog (sq_nonneg k)
      have hh := mul_le_mul_of_nonneg_left log_two (show 0 ≤ (T:ℝ) by positivity)
      linarith

theorem errors {k d : ℝ} (hk : 16 ≤ k) (hd : 1 ≤ d)
    (hr : 8*(1+log d) ≤ k*log k) :
    (k+k^2)+2*k^2*log (d*(k+k^2)) ≤ 5/8*(k*k^2*log k) := by
  have hk' : 0 < k := by linarith
  have hd' : 0 < d := by linarith
  have hk2 : 16*k ≤ k^2 := by nlinarith only [mul_le_mul_of_nonneg_right hk hk'.le]
  have ht : k+k^2 ≤ 2*k^2 := by linarith
  have hlog : log (d*(k+k^2)) ≤ log d+3*log k := by
    rw [log_mul hd'.ne' (by positivity)]
    have h := log_le_log (by positivity) ht
    rw [log_mul (by norm_num) (by positivity),log_pow] at h
    norm_num at h
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ k by linarith)]
  have hh : 1+log d+3*log k ≤ 5/16*(k*log k) := by
    have he := mul_le_mul_of_nonneg_right hk (log_nonneg (show 1 ≤ k by linarith))
    linarith
  calc
    _ ≤ 2*k^2+2*k^2*(log d+3*log k) := by gcongr
    _ = 2*k^2*(1+log d+3*log k) := by ring
    _ ≤ 2*k^2*(5/16*(k*log k)) := by gcongr
    _ = _ := by ring

theorem main_term {k T m : ℝ} (hk : 16 ≤ k) (ht : 0 ≤ T) (hm : 0 ≤ m)
    (hT : T ≤ 13*k^2*log k) :
    2*(k+k^2)*(k+k^2*T)*m ≤ 42*k^3*(k*k^2*log k)*m := by
  have hk' : 0 < k := by linarith
  have hk2 : 16*k ≤ k^2 := by nlinarith only [mul_le_mul_of_nonneg_right hk hk'.le]
  have ha : 2*(k+k^2) ≤ 3*k^2 := by linarith
  have hl := log_large hk
  have he : k ≤ k^4*log k :=
    calc
      k = k^1 := (pow_one _).symm
      _ ≤ k^4 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  have hb : k+k^2*T ≤ 14*k^4*log k := by
    linarith only [he,mul_le_mul_of_nonneg_left hT (sq_nonneg k)]
  calc
    _ ≤ 3*k^2*(14*k^4*log k)*m := by gcongr
    _ = _ := by ring

theorem finish {k x y m : ℝ} (hm : 0 ≤ m) (hx : 0 < x) (hy : 0 < y)
    (h0 : 0 ≤ k) (hk : k*y ≤ 17*x) (hr : 1 ≤ 112*k^3*m) :
    1/(112*17^3)*(y/x)^3 ≤ m := by
  have hu : y/x*k ≤ 17 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hx,mul_comm y]
    exact hk
  rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<112*17^3)]
  calc
    _ ≤ (y/x)^3*(112*k^3*m) := le_mul_of_one_le_right (by positivity) hr
    _ = 112*((y/x*k)^3)*m := by ring
    _ ≤ _ := by gcongr

end Param

/-- A uniform numerical constant, including degree one. -/
theorem dob_param_explicit (d m : ℝ) (hd : 1 ≤ d) (hm : 0 ≤ m)
    (hraw : ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ,
      (k:ℝ)^2+k+log d/log 2 ≤ Nat.primeCounting T →
      let s := (k:ℝ)^2
      let t := (k:ℝ)+s
      k*s*log k ≤ 2*t*(k+s*T)*m+t+2*s*log (d*t)) :
    1/(112*17^3)*((1+log (1+log d))/(1+log d))^3 ≤ m := by
  have hx : 1 ≤ 1+log d := le_add_of_nonneg_right (log_nonneg hd)
  obtain ⟨k,hk,hy,hr⟩ := Param.first hx
  obtain ⟨T,hT,hT'⟩ := Param.second hk (show 8*log d ≤ (k:ℝ)*log k by linarith)
  have hk' : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  have h := hraw k hk' T hT
  dsimp only at h
  have ha := Param.errors hk hd hr
  have hb := Param.main_term hk (by positivity : (0:ℝ) ≤ T) hm hT'
  have hh : 0 < (k:ℝ)*k^2*log k := by
    have : 0 < log k := by linarith [Param.log_large hk]
    positivity
  have hmul : 1 ≤ 112*(k:ℝ)^3*m := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [h,ha,hb]
  exact Param.finish hm (by linarith) (by linarith [log_nonneg hx]) (by positivity) hy hmul

/-- The optimized logarithmic ratio form of the Dobrowolski estimate. -/
theorem dob_param : ∃ c : ℝ, 0 < c ∧ ∀ d m : ℝ, 1 ≤ d → 0 ≤ m →
    (∀ k : ℕ, 2 ≤ k → ∀ T : ℕ,
      (k:ℝ)^2+k+log d/log 2 ≤ Nat.primeCounting T →
      let s := (k:ℝ)^2
      let t := (k:ℝ)+s
      k*s*log k ≤ 2*t*(k+s*T)*m+t+2*s*log (d*t)) →
    c*((1+log (1+log d))/(1+log d))^3 ≤ m :=
  ⟨1/(112*17^3),by positivity,dob_param_explicit⟩

end Directions.Critical.ComplexGap
