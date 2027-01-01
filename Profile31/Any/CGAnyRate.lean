/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Any.CGAnyFinite
public import Profile31.Fill.CGFillMahler

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Large scales accommodate arbitrary fixed sets of prescribed baseline points. -/

namespace ComplexGap

namespace AnyFill

open Fill Real Polynomial

variable {q : ℂ} {P : ℤ[X]} {n H k : ℕ} {a b L ε : ℝ}

theorem grow (hb : 0≤b) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, log k ≤ b*n^2 → N≤n := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (b*N^2))] with k hk n hn
  by_contra! hv
  exact (lt_irrefl _) (lt_of_lt_of_le (lt_of_lt_of_le hk hn) (by gcongr))

def factor (a b : ℝ) (g : ℕ) := (a+b)+(3*g+3)*(a+2*b)

theorem growth_control {c d : ℝ} (hn : 1≤n) (ha : 0≤a) (hc : 0≤c) (hd : 0≤d)
    (hb : b ≤ c*(1+log n)) (hl : L ≤ a*(1+log n)+((n:ℝ)+1)*b) :
    L ≤ (a+2*c)*n^2 ∧
      (1/(n:ℝ)+d/(n:ℝ)^2)*L ≤ b+err (a+c+d*(a+2*c)) n := by
  let X := 1+log n
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ) := by linarith
  have hx : 1 ≤ X := le_add_of_nonneg_right (log_nonneg hp)
  have hx' : X ≤ n := by unfold X;linarith [log_le_sub_one_of_pos hp']
  change L ≤ a*X+((n:ℝ)+1)*b at hl
  change b ≤ c*X at hb
  have h₁ : L ≤ (n:ℝ)*b + (a+c)*X := by linarith only [hl,hb]
  have h₂ : L ≤ (a+2*c)*X*n := by
    have h := mul_le_mul_of_nonneg_left hb hp'.le
    have h' := mul_le_mul_of_nonneg_left hp (mul_nonneg (add_nonneg ha hc) (zero_le_one.trans hx))
    linarith only [h₁,h,h']
  constructor
  · rw [sq]
    exact h₂.trans (by rw [←mul_assoc];gcongr)
  unfold err
  change _ ≤ b+(a+c+d*(a+2*c))*(X/n)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ hp'.le,mul_le_mul_of_nonneg_left h₂ hd]

theorem bound (hn : 1≤n) (hH : n^2≤H) (ha : 0≤a) (hb : 0≤b)
    (hL : 0≤L) (hl : L ≤ a*(1+log n)+((n:ℝ)+1)*b) (g : ℕ) :
    L ≤ (a+2*b)*n^2 ∧
      (1/(n:ℝ)+g/(H:ℝ)+(2*g+3)/(n:ℝ)^2)*L ≤ b+err (factor a b g) n := by
  have hw : (g:ℝ)/H ≤ (g:ℝ)/(n:ℝ)^2 := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hH)
  have ht : 1/(n:ℝ)+g/(H:ℝ)+(2*g+3)/(n:ℝ)^2 ≤ 1/(n:ℝ)+(3*g+3)/(n:ℝ)^2 := by
    simp only [div_eq_mul_inv] at hw ⊢
    linarith only [hw]
  have hb' : b ≤ b*(1+log n) := le_mul_of_one_le_right hb
    (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn)))
  obtain ⟨hu,hv⟩ := growth_control hn ha hb (show 0≤3*(g:ℝ)+3 by positivity) hb' hl
  exact ⟨hu,(mul_le_mul_of_nonneg_right ht hL).trans hv⟩

theorem mahler (hq : q≠0) (hp : P≠0) (hz : aeval q P=0) (he : 0<ε) (g N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ W : Finset ℂ, W.card≤N →
      ∃ A : Finset ℂ, W ⊆ A ∧ A.card=k ∧
        (price g A q:ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) := by
  rw [algebraMap_int_eq]
  have hz' : (complexify P).eval q=0 := by
    rwa [aeval_def,algebraMap_int_eq,←eval_map] at hz
  let a := polyFactor P
  let b := log (complexify P).mahlerMeasure
  have ha : 0≤a := polyFactor_nonneg P
  have hb : 0≤b := log_nonneg (one_le_mahlerMeasure_of_ne_zero hp)
  have hu : 0≤a+2*b := by positivity
  filter_upwards [eventually_ge_atTop 2,grow hu N,err_small (factor a b g) hu he]
    with k hk hg hs W hw
  obtain ⟨n,hn,hH,hH',ht,hk'⟩ := algebraic_parameters q hk
  have hl : 0≤1+log (1+k:ℝ) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (by positivity)))
  obtain ⟨hlog,hcost⟩ := bound hn hH' ha hb hl (logs_of_root hp hz' hn hk') g
  have hc := (log_compare hk).1.trans hlog
  have hw' : W.card ≤ width n := hw.trans ((hg n hc).trans
    ((Nat.le_self_pow (by decide) n).trans hH'))
  obtain ⟨A,hA,hcard,hp⟩ := finite hq hn hH ht hw'
  refine ⟨A,hA,hcard,?_⟩
  apply (mul_le_mul_of_nonneg_right (hp g) hl).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcost.trans (add_le_add_right (hs n hc) _)) (by positivity)

end AnyFill

end ComplexGap

end Directions.Critical
