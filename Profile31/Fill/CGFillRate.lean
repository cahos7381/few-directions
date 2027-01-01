/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! Maximal block length and the common logarithmic remainder estimate. -/

open Real

variable {q : ℂ} {k n H : ℕ} {a b L g ε : ℝ}

theorem count_words (H : ℕ) (q : ℂ) (n : ℕ) : (digits H q n).card ≤ H^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ range H, H^n := sum_le_sum fun _ _ => card_image_le.trans ih
      _ = _ := by rw [sum_const,card_range,smul_eq_mul,pow_succ']

theorem maximal (v : ℕ → ℕ) (hv : ∀ j, 1 ≤ v j) (hk : 2 ≤ k) (he : v 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ n^3*v n ≤ k ∧ k < (n+1)^3*v (n+1) := by
  let P (i : ℕ) := i^3*v i ≤ k
  have hk' : 1 ≤ k := by omega
  have hp : P 1 := by simpa [P]
  let n := Nat.findGreatest P k
  refine ⟨n,Nat.le_findGreatest hk' hp,Nat.findGreatest_spec hk' hp,?_⟩
  by_contra! hs
  have hn : n+1 ≤ k := by
    have hu := Nat.mul_le_mul_left ((n+1)^3) (hv (n+1))
    rw [mul_one] at hu
    exact (Nat.le_self_pow (by decide : (3:ℕ)≠0) _).trans (hu.trans hs)
  exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self n) hn hs

def err (a : ℝ) (n : ℕ) := a*((1+log n)/n)

theorem err_tendsto (a : ℝ) : Tendsto (err a) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have hu : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (nhds 0) := tendsto_const_nhds.div_atTop h
  unfold err
  simpa only [add_div,add_zero,mul_zero] using (hu.add hl).const_mul a

theorem err_small (a : ℝ) (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, log k ≤ b*n^2 → err a n ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((err_tendsto a).eventually (ge_mem_nhds he))
  have h : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop (b*N^2))] with k hk n hn
  apply hN
  by_contra! hv
  exact (lt_irrefl _) (lt_of_lt_of_le (lt_of_lt_of_le hk hn) (by gcongr))

theorem one_log (hn : 1 ≤ (n:ℝ)) : log ((n:ℝ)+1) ≤ 1+log n := by
  have hp : 0 < (n:ℝ) := by linarith
  have hu := log_le_log (show 0 < (n:ℝ)+1 by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hu
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem control (hn : 1 ≤ (n:ℝ)) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hb : b ≤ g*(1+log n)) (hl : L ≤ a*(1+log n)+((n:ℝ)+1)*b) :
    L ≤ (a+2*g)*n^2 ∧ (1/(n:ℝ)+6/(n:ℝ)^2)*L ≤ b+err (7*a+13*g) n := by
  let X := 1+log n
  have hp : 0 < (n:ℝ) := by linarith
  have hx : 0 ≤ X := add_nonneg zero_le_one (log_nonneg hn)
  have hx' : X ≤ n := by unfold X; linarith [log_le_sub_one_of_pos hp]
  change b ≤ g*X at hb
  change L ≤ a*X+((n:ℝ)+1)*b at hl
  have h₁ : L ≤ (n:ℝ)*b + (a+g)*X := by linarith
  have h₂ : L ≤ (a+2*g)*X*n := by
    have h := mul_le_mul_of_nonneg_left hb hp.le
    have h' := mul_le_mul_of_nonneg_left hn (show 0 ≤ (a+g)*X by positivity)
    linarith only [h₁,h,h']
  constructor
  · rw [sq]
    exact h₂.trans (by rw [←mul_assoc];gcongr)
  unfold err
  change _ ≤ b+(7*a+13*g)*(X/n)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,h₂]

end Directions.Critical.ComplexGap.Fill
