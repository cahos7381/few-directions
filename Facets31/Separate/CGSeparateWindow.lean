/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateBoxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! A maximal digit box, with either a fixed width or one equal
to the depth. The logarithmic discrepancy is at most six log L. -/

open Real

variable {n H k : ℕ} {L x b : ℝ}

theorem step_log (hx : 0<x) : log (x+1)≤log x+1/x := by
  have h := log_le_sub_one_of_pos (show 0<(x+1)/x by positivity)
  rw [log_div (by positivity) hx.ne'] at h
  have he : (x+1)/x=1+1/x := by rw [add_div,div_self hx.ne']
  linarith only [h,he]

theorem positive (hk : 2≤k) : 0<log k := log_pos (by exact_mod_cast (show 1<k by omega))

theorem window (hk : 2≤k) (hl : 64≤log (log k)) (hn : 1≤n)
    (hH : n≤H) (hu : (H:ℝ)≤log k+1)
    (h₁ : n^3*H^n ≤ k) (h₂ : k < (n+1)^3*(H+1)^(n+1)) :
    let L := log k
    (n:ℝ)*log H ≤ L ∧ L ≤ (n:ℝ)*log H+6*log L ∧
      log H ≤ log L+1/L ∧ (n:ℝ)≤L := by
  let L := log k
  have hL := positive hk
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ)≤H := by exact_mod_cast hH
  have hH' : 0<(H:ℝ) := by linarith
  have hs : (n:ℝ)*log H≤L := by
    have hm : H^n≤k := (Nat.le_mul_of_pos_left _ (show 0<n^3 by positivity)).trans h₁
    have ht := log_le_log (by positivity : 0<(H:ℝ)^n)
      (show (H:ℝ)^n ≤ (k:ℝ) by exact_mod_cast hm)
    rwa [log_pow] at ht
  have ht := log_le_log (by positivity : 0<(k:ℝ))
    (show (k:ℝ)≤((n:ℝ)+1)^3*((H:ℝ)+1)^(n+1) by exact_mod_cast h₂.le)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add,Nat.cast_one] at ht
  norm_num at ht
  have hl' : 64≤log L := hl
  have hp : 0<L := hL
  have hL' : 2≤L := by linarith [log_le_sub_one_of_pos hp]
  have hb : log H≤log L+1/L := (log_le_log hH' hu).trans (step_log hp)
  have hN : (n:ℝ)≤L := by
    by_contra! hm
    have hx : log L≤log H := log_le_log hp (hm.le.trans he)
    linarith only [hs,hm,mul_le_mul_of_nonneg_left
      (show 1≤log H by linarith) (Nat.cast_nonneg n)]
  have h₃ : log ((n:ℝ)+1)≤log L+1 := by
    have hh := log_le_log (by positivity : 0<(n:ℝ)+1) (show (n:ℝ)+1≤L+1 by linarith)
    linarith only [hh,step_log hp,(div_le_one hp).mpr (show 1≤L by linarith)]
  have h₄ : log ((H:ℝ)+1)≤log L+1 := by
    have hh := log_le_log (by positivity : 0<(H:ℝ)+1) (show (H:ℝ)+1≤L*2 by unfold L;linarith)
    rw [log_mul hp.ne' (by norm_num)] at hh
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have h₅ : (n:ℝ)*log ((H:ℝ)+1)≤(n:ℝ)*log H+1 := by
    have hh := mul_le_mul_of_nonneg_left (step_log hH') (Nat.cast_nonneg n)
    have hv : (n:ℝ)*(1/H)≤1 := by rw [←mul_div_assoc,mul_one];exact (div_le_one hH').mpr he
    linarith only [hh,hv]
  refine ⟨hs,?_,hb,hN⟩
  change L≤_
  change L≤_ at ht
  linarith only [ht,h₃,h₄,h₅,hl']

theorem sizes (hL : 0<L) (hl : 64≤log L) (hx : 1≤x)
    (hb : b≤log L+1/L) (hu : L≤x*b+6*log L) (hn : x≤L) :
    2≤x ∧ L≤2*x*log L ∧ L/x ≤ b+12*unitError L ∧ L/x^2≤4*unitError L := by
  have hp : 0<x := by linarith
  have hl' : 0<log L := by linarith
  have h₁ : x*(1/L)≤1 := by rw [←mul_div_assoc,mul_one];exact (div_le_one hL).mpr hn
  have h₂ : L≤x*log L+7*log L := by
    linarith only [hu,h₁,hl,mul_le_mul_of_nonneg_left hb hp.le]
  have h₃ : 16*log L≤L := by
    have hv := Tail.log_square hl' hL
    nlinarith [mul_le_mul_of_nonneg_left hl hl'.le]
  have hf : L≤2*x*log L := by linarith
  have ha : 2≤x := le_of_mul_le_mul_right (by linarith only [hf,h₃,hl]) hl'
  refine ⟨ha,hf,?_,?_⟩
  · have hv : 6*log L ≤ 12*unitError L*x := by
      unfold unitError
      field_simp
      linarith only [hf]
    rw [div_le_iff₀ hp]
    linarith only [hu,hv]
  unfold unitError
  field_simp
  linarith only [pow_le_pow_left₀ hL.le hf 2]

end Directions.Critical.ComplexGap.Separate
