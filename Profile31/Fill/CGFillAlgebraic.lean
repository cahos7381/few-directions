/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillUniversal
public import Profile31.Orders.CGHeight
public import Lehmer31.Complex.CGAsymptotic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! Substitution of exponential digit bounds. For an algebraic integer
the principal coefficient is the logarithm of its Mahler measure. -/

open Real

variable {q : ℂ} {k n H : ℕ} {a b C ε : ℝ}

def width (n : ℕ) := max 2 (n^3)

theorem algebraic_parameters (q : ℂ) (hk : 2 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ width n ∧ n^2 ≤ width n ∧
      n^3*(digits (width n) q n).card ≤ k ∧
      k < (n+1)^3*(digits ((n+1)^3) q (n+1)).card := by
  let v (j : ℕ) := (digits (width j) q j).card
  have hv (j : ℕ) : 1 ≤ v j := card_pos.mpr ⟨0,digit_zero (le_max_left ..) q j⟩
  have he : v 1 ≤ k := by
    apply (count_words (width 1) q 1).trans
    simpa [width] using hk
  obtain ⟨n,hn,hs,ht⟩ := maximal v hv hk he
  have hu : width (n+1) = (n+1)^3 :=
    max_eq_right ((show 2 ≤ n+1 by omega).trans (Nat.le_self_pow (by decide) _))
  refine ⟨n,hn,le_max_left ..,(Nat.pow_le_pow_right hn (by decide : 2 ≤ 3)).trans
    (le_max_right ..),hs,?_⟩
  unfold v at ht
  rwa [hu] at ht

theorem algebraic_test (hq : 1 < ‖q‖) (hk : 2 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ n : ℕ, 1 ≤ n → k < (n+1)^3*(digits ((n+1)^3) q (n+1)).card →
        1+log (1+k:ℝ) ≤ a*(1+log n)+((n:ℝ)+1)*b) :
    ∃ (A : Finset ℂ) (n : ℕ), 0∈A ∧ 1∈A ∧ A.card=k ∧ 1≤n ∧
      log k ≤ (a+2*b)*n^2 ∧
      (cost A q:ℝ)*(1+log (1+k:ℝ)) ≤ (k:ℝ)*(b+err (7*a+13*b) n) := by
  obtain ⟨n,hn,hw,hw',hs,ht⟩ := algebraic_parameters q hk
  obtain ⟨A,h₀,h₁,hk',hf⟩ := finite hq hk hn hw hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : b ≤ b*(1+log n) :=
    le_mul_of_one_le_right hb (le_add_of_nonneg_right (log_nonneg hn'))
  obtain ⟨hlog,he⟩ := control hn' ha hb hb' (hg n hn ht)
  have hL : 0 ≤ 1+log (1+k:ℝ) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hv : 1/(width n:ℝ) ≤ 1/(n:ℝ)^2 := by
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw')
  have hr : 1/(n:ℝ)+1/(width n:ℝ)+5/(n:ℝ)^2 ≤ 1/(n:ℝ)+6/(n:ℝ)^2 := by
    simp only [div_eq_mul_inv] at hv ⊢
    linarith only [hv]
  refine ⟨A,n,h₀,h₁,hk',hn,(log_compare hk).1.trans hlog,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right hf hL)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hr hL).trans he) (by positivity)

theorem logs_of_growth (hC : 1<C)
    (hg : ∀ n : ℕ, ((digits (n^3) q n).card:ℝ) ≤ C^n)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (ht : k < (n+1)^3*(digits ((n+1)^3) q (n+1)).card) :
    1+log (1+k:ℝ) ≤ 5*(1+log n)+((n:ℝ)+1)*log C := by
  have hu : (k:ℝ) ≤ ((n:ℝ)+1)^3*C^(n+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hg (n+1))
      (show 0 ≤ ((n:ℝ)+1)^3 by positivity))
    exact_mod_cast ht.le
  have hC' : 0 < C := by linarith
  have h := log_le_log (by positivity) hu
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add,Nat.cast_one] at h
  norm_num at h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [one_log hn',(log_compare hk).2,log_nonneg hn']

theorem all_algebraic (hq : 1 < ‖q‖) (hi : IsAlgebraic ℚ q) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (cost A q:ℝ)*(1+log (1+k:ℝ)) ≤ C*k := by
  obtain ⟨C,hC,hg⟩ := digits_exponential q hi
  have hC' := log_nonneg hC.le
  refine ⟨35+14*log C,by positivity,?_⟩
  intro k hk
  obtain ⟨A,n,h₀,h₁,ha,hn,_,hh⟩ := algebraic_test hq hk (show (0:ℝ)≤5 by norm_num)
    hC' (fun _ => logs_of_growth hC hg hk)
  have he : (1+log n)/(n:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ) by positivity)]
  refine ⟨A,h₀,h₁,ha,hh.trans ?_⟩
  rw [mul_comm (35+14*log C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold err
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 7*5+13*log C by positivity)
  linarith

def factor (q : ℂ) := 3+log 11+degreeFactor q

theorem factor_nonneg (q : ℂ) : 0 ≤ factor q := by
  have hx := log_nonneg (by norm_num : (1:ℝ)≤11)
  unfold factor degreeFactor
  positivity

theorem logs_of_integral (hi : IsIntegral ℤ q) (hn : 1 ≤ n)
    (ht : k < (n+1)^3*(digits ((n+1)^3) q (n+1)).card) :
    1+log (1+k:ℝ) ≤ factor q*(1+log n)+((n:ℝ)+1)*log (mass q) := by
  let d := (digits ((n+1)^3) q (n+1)).card
  let m := (n+1)*d
  have hv : 1+k ≤ (n+1)^2*(1+m) := by
    have hm : (n+1)^2*m = (n+1)^3*d := by unfold m;ring
    rw [Nat.mul_add,Nat.mul_one,hm]
    exact Nat.add_le_add (one_le_pow₀ (by omega)) ht.le
  have hv' : 1+(k:ℝ) ≤ ((n:ℝ)+1)^2*(1+m) := by exact_mod_cast hv
  have hv'' := log_le_log (by positivity) hv'
  rw [log_mul (by positivity) (by positivity),log_pow] at hv''
  norm_num at hv''
  have hu := tower_upper hi (show 2 ≤ n+1 by omega)
    (show m ≤ (n+1)*(digits ((n+1)^3) q (n+1)).card from le_rfl)
  rw [Nat.cast_add,Nat.cast_one] at hu
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ log n := log_nonneg hn'
  have hD : 0 ≤ degreeFactor q := by unfold degreeFactor;positivity
  have hx := log_nonneg (by norm_num : (1:ℝ)≤11)
  have hy := mul_le_mul_of_nonneg_left (one_log hn') hD
  have hz := mul_nonneg hx hlog
  unfold factor
  linarith [one_log hn']

theorem integral (hq : 1 < ‖q‖) (hi : IsIntegral ℤ q) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (cost A q:ℝ)*(1+log (1+k:ℝ)) ≤ (k:ℝ)*(log (mass q)+ε) := by
  have ha := factor_nonneg q
  have hb := log_nonneg (mass_one q)
  have hs := err_small (7*factor q+13*log (mass q))
    (show 0 ≤ factor q+2*log (mass q) by positivity) he
  filter_upwards [eventually_ge_atTop 2,hs] with k hk hh
  obtain ⟨A,n,h₀,h₁,ha,_,hL,hc⟩ :=
    algebraic_test hq hk ha hb (fun _ => logs_of_integral hi)
  exact ⟨A,h₀,h₁,ha,hc.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hh n hL) _) (by positivity))⟩

end Directions.Critical.ComplexGap.Fill
