/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeParallel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres
variable {T : Finset Point} {p z w : Point} {A W : Finset ℂ}
variable {d r k n b s : ℕ} {S : Finset Chart} {a : ℝ}

theorem parallel_uniform (s b : ℕ) (hd : 1≤d) (ha : 0<a) :
    ∀ᶠ k : ℕ in atTop, ∀ S : Finset Chart, (∀ g∈S,g.1=1) → S.card ≤ s →
      ∀ W : Finset ℂ, W.card≤b →
      ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ value d k (ComplexGap.Two.joint S A).card < a := by
  let D : ℝ := s+s+(s:ℝ)*(b+1:ℝ)
  have hD : 0≤D := by unfold D;positivity
  have ht : Tendsto (fun k : ℕ => log k ^ (s+2)/(k:ℝ)) atTop (nhds 0) :=
    isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop b, Strip.scale,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (D+1)),ht.eventually (gt_mem_nhds zero_lt_one),
    loglog_top.eventually (eventually_gt_atTop (D*2/a))] with k hb hh hL hh' hv S hs hS W hW
  obtain ⟨hk,hl,hℓ,_⟩ := hh
  change D+1≤log k at hL
  let n := ⌊log k⌋₊
  have hn : 1≤n := (Nat.le_floor (by simpa using hl : ((1:ℕ):ℝ)≤log k))
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn₀ : (n:ℝ)≤log k := Nat.floor_le (zero_le_one.trans hl)
  have hn₁ : log k < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hp := zero_lt_one.trans_le hn'
  have hf : n^(S.card+2)≤k := by
    refine (Nat.pow_le_pow_right hn (Nat.add_le_add_right hS 2)).trans ?_
    rw [div_lt_iff₀ (by positivity),one_mul] at hh'
    exact_mod_cast (pow_le_pow_left₀ (by positivity) hn₀ (s+2)).trans hh'.le
  obtain ⟨A,hA,he,hj⟩ := parallel_fill hs hn (hW.trans hb) hf
  have hu : ((ComplexGap.Two.joint S A).card:ℝ)/k ≤ D/n := by
    apply hj.trans
    apply div_le_div_of_nonneg_right _ hp.le
    unfold Wulff.factor D
    rw [Nat.cast_one,div_one]
    apply (add_le_add (le_refl _) (div_le_self (by positivity) hn')).trans
    gcongr
  refine ⟨A,hA,he,?_⟩
  have h₀ : D/n ≤ 1 := (div_le_one hp).mpr (by linarith)
  rw [value,div_lt_iff₀ (zero_lt_one.trans_le hℓ)]
  have hx := pow_le_pow_of_le_one (by positivity) (hu.trans h₀) hd
  rw [pow_one] at hx
  refine (mul_le_mul_of_nonneg_right (hx.trans hu) (zero_le_one.trans hl)).trans_lt ?_
  rw [div_lt_iff₀ ha] at hv
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith only [mul_lt_mul_of_pos_right hv hp,
    mul_le_mul_of_nonneg_left (by linarith : log k ≤ 2*(n:ℝ)) hD]


end Free

end Levels

end ComplexGap

end Directions.Critical
