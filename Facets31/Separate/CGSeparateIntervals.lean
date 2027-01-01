/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! Explicit intervals at prescribed sizes. For the maximum, the
same integer depth works for all nonzero multipliers in the upper
bound and for all transcendental ones in the lower bound. -/

open Real LocalSize

variable {q : ℂ} {n k : ℕ} {x y : ℝ}

def scaled (price : Finset ℂ → ℕ) (k : ℕ) (mark : Bool) :=
  (leastLoss price k mark:ℝ)*log k/k

theorem lower_of (price : Finset ℂ → ℕ) (hk : 2≤k) (mark : Bool)
    (h : ∀ A : Finset ℂ, A.card=k → (k:ℝ)*x≤(price A:ℝ)*log k) :
    x ≤ scaled price k mark := by
  obtain ⟨A,ha,he⟩ := test_attained price hk mark
  unfold scaled
  rw [le_div_iff₀ (by positivity),mul_comm,←he]
  exact h A ha.1

theorem upper_of (price : Finset ℂ → ℕ) (hk : 2≤k) (mark : Bool)
    (h : ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ (price A:ℝ) ≤ (k:ℝ)*x)
    (hu : x*log k≤y) :
    scaled price k mark ≤ y := by
  obtain ⟨A,h₀,h₁,ha,hA⟩ := h
  have ht := (Nat.cast_le.mpr (least_le price mark ha h₀ h₁)).trans hA
  unfold scaled
  rw [div_le_iff₀ (by positivity),mul_comm y]
  exact (mul_le_mul_of_nonneg_right ht (log_natCast_nonneg k)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))

theorem mismatch_upper (hq : q≠0) (hk : 2≤k) (hl : 64≤log (log k)) (mark : Bool) :
    let L := log k
    scaled (mismatch q) k mark ≤ log L+1+30*unitError L := by
  let L := log k
  let H := ⌈L⌉₊
  have hp : 0<L := positive hk
  have hx : 64≤log L := hl
  have hL : 2≤L := by linarith [log_le_sub_one_of_pos hp]
  have he : L≤(H:ℝ) := Nat.le_ceil _
  have hu : (H:ℝ)≤L+1 := (Nat.ceil_lt_add_one hp.le).le
  have hH : 2≤H := by exact_mod_cast (show (2:ℝ)≤H by linarith)
  have hs : H≤k := Nat.ceil_le.mpr ((log_le_sub_one_of_pos (show 0<(k:ℝ) by positivity)).trans (sub_le_self _ zero_le_one))
  obtain ⟨n,hn,h₁,h₂⟩ := Fill.maximal (fun j => H^j) (fun j => by
    change 0<H^j;positivity) hk (by simpa)
  have hb : (n:ℝ)*log H≤L := by
    have hm : H^n≤k := (Nat.le_mul_of_pos_left _ (show 0<n^3 by positivity)).trans h₁
    have ht := log_le_log (by positivity : 0<(H:ℝ)^n)
      (show (H:ℝ)^n ≤ k by exact_mod_cast hm)
    rwa [log_pow] at ht
  have hN : n≤H := by
    have ht := hx.trans (log_le_log hp he)
    have hv : (n:ℝ)≤L := by
      linarith only [hb,mul_le_mul_of_nonneg_left (show 1≤log H by linarith)
        (Nat.cast_nonneg n)]
    exact_mod_cast hv.trans he
  have hs' : k<(n+1)^3*(H+1)^(n+1) := h₂.trans_le (by gcongr;omega)
  obtain ⟨_,ha,hb',hc⟩ := window hk hl hn hN hu h₁ hs'
  obtain ⟨hn',_,hd,hv⟩ := sizes hp hx (by exact_mod_cast hn : 1≤(n:ℝ)) hb' ha hc
  apply upper_of _ hk mark (sum_block hq (by exact_mod_cast hn') hH h₁)
  have ht : L/H ≤ 1 := (div_le_one (by positivity : 0<(H:ℝ))).mpr he
  have hr : 1/L≤unitError L := div_le_div_of_nonneg_right (by nlinarith) hp.le
  have hg : 0≤unitError L := by unfold unitError; positivity
  change log H ≤ log L+1/L at hb'
  change _*L≤log L+1+30*unitError L
  simp only [div_eq_mul_inv] at ht hr hd hv hb' ⊢
  linarith only [ht,hr,hd,hv,hb',hg]

theorem mismatch_interval (ht : Transcendental ℚ q) (hk : 2≤k)
    (hl : 64≤log (log k)) (mark : Bool) :
    let L := log k
    log L+1-10*unitError L ≤ scaled (mismatch q) k mark ∧
      scaled (mismatch q) k mark ≤ log L+1+30*unitError L := by
  refine ⟨lower_of _ hk mark ?_,mismatch_upper ht.ne_zero hk hl mark⟩
  intro A ha
  subst k
  exact mismatch_lower ht hk hl

theorem balanced (hk : 2≤k) (hl : 64≤log (log k)) :
    ∃ n : ℕ, let L := log k
      2≤n ∧ n^3*n^n≤k ∧ (n:ℝ)*log n≤L ∧ L/n≤log n+12*unitError L ∧
      L/(n:ℝ)^2≤4*unitError L ∧ log L/2≤log n ∧ log n≤log L := by
  let L := log k
  have hp : 0<L := positive hk
  have hx : 64≤log L := hl
  obtain ⟨n,hn,h₁,h₂⟩ := Fill.maximal (fun i => i^i) (fun j => by
    cases j with
    | zero => simp
    | succ j => change 0<(j+1)^(j+1);positivity) hk (by simpa using (show 1≤k by omega))
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hb : (n:ℝ)*log n≤L := by
    have hm : n^n≤k := (Nat.le_mul_of_pos_left _ (show 0<n^3 by positivity)).trans h₁
    have ht := log_le_log (by positivity : 0<(n:ℝ)^n)
      (show (n:ℝ)^n ≤ k by exact_mod_cast hm)
    rwa [log_pow] at ht
  have hN : (n:ℝ)≤L := by
    by_contra! hh
    have ht := hx.trans (log_le_log hp hh.le)
    linarith only [hb,hh,mul_le_mul_of_nonneg_left (show 1≤log n by linarith)
      (Nat.cast_nonneg n)]
  obtain ⟨_,ha,hb',hc⟩ := window hk hl hn (le_refl n) (hN.trans
    (le_add_of_nonneg_right zero_le_one)) h₁ h₂
  obtain ⟨h₂',hv,hd,hu⟩ := sizes hp hx hn' hb' ha hc
  have hh : log L/2≤log n := by
    have hlog := log_le_log hp hv
    rw [log_mul (by positivity) (by linarith : log L≠0),log_mul (by norm_num)
      (by positivity)] at hlog
    have hh := (Sharp.cutoff_bounds hx).1
    unfold Sharp.cutoff at hh
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  exact ⟨n,by exact_mod_cast h₂',h₁,hb,hd,hu,hh,log_le_log (by positivity) hN⟩

theorem balanced_interval (ht : Transcendental ℚ q) (hk : 2≤k) (hl : 64≤log (log k))
    (mark : Bool) :
    ∃ n : ℕ, let L := log k
      2≤n ∧ (n:ℝ)*log n≤L ∧ L/n≤log n+12*unitError L ∧
      log L/2≤log n ∧ log n≤log L ∧
      log n-10*unitError L ≤ scaled (worst q) k mark ∧
      scaled (worst q) k mark ≤ log n+20*unitError L := by
  obtain ⟨n,hn,hs,h₁,h₂,h₃,h₄,h₅⟩ := balanced hk hl
  refine ⟨n,hn,h₁,h₂,h₄,h₅,lower_of _ hk mark ?_,
    upper_of _ hk mark (worst_block ht.ne_zero hn hs) ?_⟩
  · intro A ha
    subst k
    exact worst_lower ht hk hl (by positivity : 0<(n:ℝ)) h₅ h₁
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

end Directions.Critical.ComplexGap.Separate
