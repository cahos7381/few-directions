/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! A universal second-order bound with alphabet size equal to the
ceiling of log k. No arithmetic assumption on the multiplier is needed. -/

open Real

variable {q : ℂ} {k n H : ℕ} {ε : ℝ}

theorem comparison {L : ℝ} (hn : 1 ≤ (n:ℝ)) (hL : 2 ≤ L)
    (hH : L ≤ H) (hH' : (H:ℝ) ≤ L+1)
    (hsize : L ≤ 3*log ((n:ℝ)+1)+((n:ℝ)+1)*log H) :
    L ≤ 15*n^2 ∧ (1/(n:ℝ)+1/(H:ℝ)+5/(n:ℝ)^2)*L ≤
      log L+1+1/L+err 99 n := by
  have hp : 0 < (n:ℝ) := by linarith
  have hl : 0 < L := by linarith
  have hh : 0 < (H:ℝ) := by linarith
  have hb : 0 ≤ log H := log_nonneg (by linarith)
  have hb' : 0 ≤ log n := log_nonneg hn
  have hu : (H:ℝ) ≤ 2*n*(4+log H) := by
    have h : log ((n:ℝ)+1) ≤ n := by linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]
    nlinarith only [hH',hsize,h,hn,mul_le_mul_of_nonneg_right hn hb]
  have hv : log H ≤ 6*(1+log n) := by
    have h := log_le_log hh hu
    have ht : 0 < 4+log H := by linarith
    rw [log_mul (by positivity) ht.ne',log_mul (by norm_num) hp.ne'] at h
    have h' := log_le_sub_one_of_pos (show 0 < (4+log H)/2 by positivity)
    rw [log_div ht.ne' (by norm_num)] at h'
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have he : log H ≤ log L+1/L := by
    have h := log_le_sub_one_of_pos (show 0 < (H:ℝ)/L by positivity)
    rw [log_div hh.ne' hl.ne'] at h
    have h' : (H:ℝ)/L ≤ 1+1/L := by
      rw [div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
      linarith
    linarith
  have hsize' : L ≤ 3*(1+log n)+((n:ℝ)+1)*log H := by linarith [one_log hn]
  obtain ⟨hu',hv'⟩ := control hn (by norm_num) (by norm_num) hv hsize'
  norm_num at hu' hv'
  have h₁ : 1/(H:ℝ)*L ≤ 1 := by rwa [one_div,inv_mul_le_iff₀ hh,mul_one]
  have h₂ : 0 ≤ 1/(n:ℝ)^2*L := by positivity
  simp only [div_eq_mul_inv,one_mul] at hv' h₁ h₂ he ⊢
  exact ⟨hu',by linarith only [hv',h₁,h₂,he]⟩

theorem universal_parameters (hk : 2 ≤ k) (hl : 2 ≤ log k) :
    ∃ n H : ℕ, 1 ≤ n ∧ 2 ≤ H ∧ n^3*H^n ≤ k ∧ log k ≤ 15*n^2 ∧
      (1/(n:ℝ)+1/(H:ℝ)+5/(n:ℝ)^2)*log k ≤
        log (log k)+1+1/log k+err 99 n := by
  let H := ⌈log k⌉₊
  have hk' : 0 < (k:ℝ) := by positivity
  have hH : log k ≤ H := Nat.le_ceil _
  have hH' : (H:ℝ) ≤ log k+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hx : 2 ≤ H := by exact_mod_cast hl.trans hH
  have hy : H ≤ k := by
    exact_mod_cast (show (H:ℝ) ≤ k by linarith [log_le_sub_one_of_pos hk'])
  obtain ⟨n,hn,hs,ht⟩ := maximal (fun j => H^j) (fun j => one_le_pow₀ (by omega))
    hk (by simpa)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : (k:ℝ) ≤ ((n:ℝ)+1)^3*H^(n+1) := by exact_mod_cast ht.le
  have hv := log_le_log hk' hu
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add,Nat.cast_one] at hv
  norm_num at hv
  exact ⟨n,H,hn,hx,hs,comparison hn' hl hH hH' hv⟩

theorem universal (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, 1 < ‖q‖ →
    ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card=k ∧
      (cost A q:ℝ)*log k ≤ (k:ℝ)*(log (log k)+1+ε) := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun k : ℕ => 1/log k) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht
  have he' := half_pos he
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop 2),
    hh.eventually (ge_mem_nhds he'),err_small 99 (show (0:ℝ) ≤ 15 by norm_num) he']
    with k hk hl h₁ h₂ q hq
  obtain ⟨n,H,hn,hH,hs,hg,hv⟩ := universal_parameters hk hl
  have hd := (Nat.mul_le_mul_left (n^3) (count_words H q n)).trans hs
  obtain ⟨A,h₀,hA,ha,hcost⟩ := finite hq hk hn hH hd
  refine ⟨A,h₀,hA,ha,?_⟩
  change 2 ≤ log (k:ℝ) at hl
  change 1/log (k:ℝ) ≤ ε/2 at h₁
  apply le_trans (mul_le_mul_of_nonneg_right hcost (by linarith : 0 ≤ log (k:ℝ)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv.trans (by linarith [h₂ n hg])) (by positivity)

theorem log_compare (hk : 2 ≤ k) : log k ≤ 1+log (1+k:ℝ) ∧
    1+log (1+k:ℝ) ≤ log k+2 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 < (k:ℝ) := by positivity
  constructor
  · linarith [log_le_log hp (show (k:ℝ) ≤ 1+k by linarith)]
  rw [add_comm 1 (k:ℝ)]
  linarith [one_log hk']

theorem crude (A : Finset ℂ) (ha : A.card=k) (hk : 2 ≤ k) (q : ℂ) :
    (cost A q:ℝ) ≤ 3*k := by
  have ht := edge_le (·+1) A
  have hd := edge_le (q*·) A
  exact_mod_cast (show cost A q ≤ 3*k by unfold cost;omega)

theorem all_universal :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2 ≤ k → ∀ q : ℂ, 1<‖q‖ →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (cost A q:ℝ)*(1+log (1+k:ℝ)) ≤ C*k*(1+log (1+log (1+k:ℝ))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (universal (show (0:ℝ)<1 by norm_num))
  let C := 8+3*(1+log (1+N:ℝ))
  have hC : 8 ≤ C := by
    have := log_nonneg (show (1:ℝ)≤1+N by simp)
    unfold C
    linarith
  refine ⟨C,by linarith,?_⟩
  intro k hk q hq
  have hy : 1 ≤ 1+log (1+k:ℝ) :=
    le_add_of_nonneg_right (log_nonneg (show (1:ℝ) ≤ 1+k by simp))
  have hz := log_nonneg hy
  by_cases hs : N ≤ k
  · obtain ⟨A,h₀,h₁,ha,h⟩ := hN k hs q hq
    have hlog : 0 < log k := log_pos (by exact_mod_cast (show 1 < k by omega))
    have hcmp := log_le_log hlog (log_compare hk).1
    have hu := mul_le_mul_of_nonneg_left (log_compare hk).2 (Nat.cast_nonneg (cost A q) (α:=ℝ))
    have hv : log (log k) + 1+1+6 ≤ 8*(1+log (1+log (1+k:ℝ))) := by linarith
    refine ⟨A,h₀,h₁,ha,?_⟩
    calc
      _ ≤ (k:ℝ)*(log (log k)+1+1+6) := by linarith only [hu,h,crude A ha hk q]
      _ ≤ (k:ℝ)*(8*(1+log (1+log (1+k:ℝ)))) := by gcongr
      _ = 8*k*(1+log (1+log (1+k:ℝ))) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨A,h₀,h₁,ha,_⟩ := extend (B:=∅) hk (by simp)
  have hl : 1+log (1+k:ℝ) ≤ 1+log (1+N:ℝ) := by gcongr; omega
  have hu : 3*(1+log (1+k:ℝ)) ≤ C := by unfold C; linarith
  refine ⟨A,h₀,h₁,ha,?_⟩
  calc
    _ ≤ 3*k*(1+log (1+k:ℝ)) :=
      mul_le_mul_of_nonneg_right (crude A ha hk q) (by linarith)
    _ = 3*(1+log (1+k:ℝ))*k := by ring
    _ ≤ C*k := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by have : 0<C := by linarith
                                        positivity) (by linarith)

end Directions.Critical.ComplexGap.Fill
