/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Any.CGAnyRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A weighted logarithmic estimate with a growing protected set. -/

namespace ComplexGap

namespace AnyFill

open Real Fill

variable {k g n H : ℕ} {ε L : ℝ}

def logFactor (g : ℕ) : ℝ := 7+2*g

def logError (g : ℕ) : ℝ :=
  3+logFactor g+(2*g+3)*(3+2*logFactor g)

theorem compare (hg : 1≤g) (hn : 1≤n) (hl : 2≤L)
    (hH : (g:ℝ)*L ≤ H) (hH' : (H:ℝ) ≤ g*L+1)
    (hs : L ≤ 3*log ((n:ℝ)+1)+((n:ℝ)+1)*log H) :
    L ≤ (3+2*logFactor g)*n^2 ∧
      (1/(n:ℝ)+g/(H:ℝ)+(2*g+3)/(n:ℝ)^2)*L ≤
        log L+log g+1+1/L+err (logError g) n := by
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < L := by linarith
  have hu : L ≤ (g:ℝ)*L := le_mul_of_one_le_left hp.le hg'
  have hh : 0 < (H:ℝ) := hp.trans_le (hu.trans hH)
  have h₁ : 0 ≤ log H := log_nonneg (by linarith)
  have h₂ : 0 ≤ log n := log_nonneg hn'
  have hc : (H:ℝ) ≤ 2*g*n*(3+log H) := by
    have h : L ≤ (n:ℝ)*(3+2*log H) := by
      have hv := log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
      nlinarith only [hs,hv,mul_le_mul_of_nonneg_right hn' h₁]
    have h' := one_le_mul_of_one_le_of_one_le hg' hn'
    nlinarith only [hH',h',mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g)]
  have hv : log H ≤ logFactor g*(1+log n) := by
    have h := log_le_log hh hc
    have ht : 0 < 3+log H := by positivity
    rw [log_mul (by positivity) ht.ne',log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity)] at h
    have h' := log_le_sub_one_of_pos (show 0 < (3+log H)/2 by positivity)
    rw [log_div ht.ne' (by norm_num)] at h'
    unfold logFactor
    nlinarith only [h,h',h₂,log_le_sub_one_of_pos (show 0 < (g:ℝ) by positivity),
      log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),mul_nonneg (Nat.cast_nonneg g) h₂]
  have he : log H ≤ log L + log g + 1/L := by
    have ht := log_le_sub_one_of_pos (show 0 < (H:ℝ)/(g*L) by positivity)
    rw [log_div hh.ne' (by positivity),log_mul (by positivity) hp.ne'] at ht
    have he' : (H:ℝ)/(g*L) ≤ 1+1/(g*L) := by
      rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
      linarith
    linarith [one_div_le_one_div_of_le hp hu]
  have hu' : L ≤ 3*(1+log n)+((n:ℝ)+1)*log H := by linarith [one_log hn']
  obtain ⟨ht,hr⟩ := growth_control hn (by norm_num)
    (show 0≤logFactor g by unfold logFactor;positivity) (show 0≤2*(g:ℝ)+3 by positivity) hv hu'
  have hw : (g:ℝ)/H*L ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hh,one_mul]
    exact hH
  unfold logError
  exact ⟨ht,by linarith only [hr,hw,he]⟩

theorem universal (hg : 1≤g) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 → ∀ W : Finset ℂ, W.card≤⌈(g:ℝ)*log k⌉₊ →
      ∃ A : Finset ℂ, W ⊆ A ∧ A.card=k ∧
        (price g A q:ℝ)*log k ≤ (k:ℝ)*(log (log k)+log g+1+ε) := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun k : ℕ => 1/log k) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht
  have hm : Tendsto (fun k : ℕ => (g:ℝ)*(log k/k)) atTop (nhds 0) := by
    have h : Tendsto (fun k : ℕ => log (k:ℝ)/k) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h.const_mul (g:ℝ)
  have hε := half_pos he
  have hconst : 0 ≤ 3+2*logFactor g := by unfold logFactor;positivity
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop 2),
    hh.eventually (ge_mem_nhds hε),hm.eventually (ge_mem_nhds zero_lt_one),
    err_small (logError g) hconst hε] with k hk hl h₁ h₂ h₃ q hq W hw
  let H := ⌈(g:ℝ)*log k⌉₊
  change 2 ≤ log (k:ℝ) at hl
  change 1/log (k:ℝ) ≤ ε/2 at h₁
  change (g:ℝ)*(log k/k) ≤ 1 at h₂
  have hH : (g:ℝ)*log k ≤ H := Nat.le_ceil _
  have hu : 2≤(g:ℝ)*log k :=
    hl.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast hg))
  have hH' : (H:ℝ) ≤ g*log k+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hx : 2≤H := by exact_mod_cast hu.trans hH
  have hy : H≤k := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<k),one_mul] at h₂
    exact Nat.ceil_le.mpr h₂
  obtain ⟨n,hn,hs,ht'⟩ := maximal (fun j => H^j) (fun j => one_le_pow₀ (by omega))
    hk (by simpa)
  have hc : (k:ℝ) ≤ ((n:ℝ)+1)^3*H^(n+1) := by exact_mod_cast ht'.le
  have hv := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add,Nat.cast_one] at hv
  norm_num at hv
  obtain ⟨hf,hb⟩ := compare hg hn hl hH hH' hv
  have hd := (Nat.mul_le_mul_left (n^3) (count_words H q n)).trans hs
  obtain ⟨A,hA,ha,hcost⟩ := finite hq hn hx hd hw
  refine ⟨A,hA,ha,?_⟩
  apply (mul_le_mul_of_nonneg_right (hcost g) (by linarith : 0 ≤ log (k:ℝ))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (by linarith [h₃ n hf])) (by positivity)

end AnyFill

end ComplexGap

end Directions.Critical
