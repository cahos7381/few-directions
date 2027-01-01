/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! Exact cardinality digit towers. The two components are bounded
separately before applying a maximum or sum. -/

open Real Fill LocalSize

variable {q : ℂ} {A : Finset ℂ} {n H k : ℕ}

theorem build (hq : q≠0) (hn : 2≤n) (hH : 2≤H) (hs : n^3*H^n≤k) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (dilate A q:ℝ) ≤ (k:ℝ)*(1/(n:ℝ)+2/(n:ℝ)^2) ∧
      (translate A:ℝ) ≤ (k:ℝ)*(1/(H:ℝ)+2/(n:ℝ)^2) := by
  let v := AnyFill.volume q n H
  have hn' : 1≤n := by omega
  have hv : 2≤v := hH.trans (AnyFill.volume_lower q hn' hH)
  have hp : v*n^2≤k := by
    apply (Nat.mul_le_mul_right _ (AnyFill.volume_upper q n H)).trans
    rw [mul_comm,←mul_assoc,←pow_succ]
    exact (Nat.mul_le_mul_left _ (count_words ..)).trans hs
  have hk : 2≤k := hv.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans hp)
  obtain ⟨B,hb,ht,hd⟩ := AnyFill.many hq hn' hH ((k-2)/v)
  change B.card=(k-2)/v*v at hb
  have hbk : B.card ≤ k-2 := hb.trans_le (Nat.div_mul_le_self ..)
  obtain ⟨A,h₀,h₁,ha,hU⟩ := Fill.extend hk hbk
  have hmiss : (A \ B).card ≤ 2*v := by
    have hsum := card_sdiff_add_card_eq_card hU
    have hrem := Nat.mod_add_div' (k-2) v
    have hl := Nat.mod_lt (k-2) (by omega : 0<v)
    omega
  have hl : (v:ℝ) ≤ (k:ℝ)/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
    exact_mod_cast hp
  have aux (f : ℂ → ℂ) (m : ℕ) (hm : 2≤m) (he : m*edge f B ≤ B.card) :
      (edge f A:ℝ)≤(k:ℝ)*(1/(m:ℝ)+2/(n:ℝ)^2) := by
    have hh : (edge f B:ℝ) ≤ (k:ℝ)/m := by
      rw [le_div_iff₀ (by positivity : (0:ℝ)<m),mul_comm]
      exact_mod_cast he.trans (show B.card≤k by omega)
    have hu : (edge f A:ℝ)≤(edge f B:ℝ)+2*v := by
      exact_mod_cast (add_points hU f).trans (Nat.add_le_add_left hmiss _)
    simp only [div_eq_mul_inv] at hh hl ⊢
    linarith only [hu,hh,hl]
  exact ⟨A,h₀,h₁,ha,aux (q*·) _ hn hd,aux (·+1) _ hH ht⟩

theorem sum_block (hq : q≠0) (hn : 2≤n) (hH : 2≤H) (hs : n^3*H^n≤k) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (mismatch q A:ℝ) ≤ (k:ℝ)*(1/(n:ℝ)+1/(H:ℝ)+4/(n:ℝ)^2) := by
  obtain ⟨A,h₀,h₁,ha,hd,ht⟩ := build hq hn hH hs
  refine ⟨A,h₀,h₁,ha,?_⟩
  rw [show (mismatch q A:ℝ)=(translate A:ℝ)+dilate A q from Nat.cast_add ..]
  simp only [div_eq_mul_inv] at hd ht ⊢
  linarith only [hd,ht]

theorem worst_block (hq : q≠0) (hn : 2≤n) (hs : n^3*n^n≤k) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (worst q A:ℝ) ≤ (k:ℝ)*(1/(n:ℝ)+2/(n:ℝ)^2) := by
  obtain ⟨A,h₀,h₁,ha,hd,ht⟩ := build hq hn hn hs
  refine ⟨A,h₀,h₁,ha,?_⟩
  rw [worst,Nat.cast_max]
  exact max_le ht hd

end Directions.Critical.ComplexGap.Separate
