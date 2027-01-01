/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripInteger
public import Profile31.TypeComplete

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

/-! Normalize all fixed templates on the scale k log log k / log k. -/

open Real Fibres GrowthTypes
variable {d k : ℕ} {b : Bool} {T : Finset Point}

def normalized (T : Finset Point) (mark : ℕ → Bool) (k : ℕ) : ℝ :=
  (leastExcess T k (mark k):ℝ)*log k/((k:ℝ)*log (log k))

theorem scale :
    ∀ᶠ k : ℕ in atTop, 2≤k ∧ 1≤log k ∧ 1≤log (log k) ∧ log k ≤ W k ∧
      W k ≤ 3*log k ∧ log (log k) ≤ factor true k := by
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1),loglog_top.eventually (eventually_ge_atTop 1)] with k hk hl hh
  change 1≤log k at hl
  have h₁ : 1≤(k:ℝ) := by exact_mod_cast (by omega : 1≤k)
  have h₂ : (0:ℝ)<k := by positivity
  have hw : log k ≤ W k :=
    (log_le_log h₂ (le_add_of_nonneg_left zero_le_one)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨hk,hl,hh,hw,?_,(log_le_log (zero_lt_one.trans_le hl) hw).trans
    (le_add_of_nonneg_left zero_le_one)⟩
  have hu := log_le_log (show (0:ℝ)<1+k by positivity) (show 1+(k:ℝ) ≤ 2*k by linarith)
  rw [log_mul (by norm_num) h₂.ne'] at hu
  unfold W
  linarith only [hl,hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem nonneg (T : Finset Point) (mark : ℕ → Bool) :
    ∀ᶠ k : ℕ in atTop, 0≤normalized T mark k := by
  filter_upwards [scale] with k hh
  have hl := zero_lt_one.trans_le hh.2.1
  have hll := zero_lt_one.trans_le hh.2.2.1
  unfold normalized
  positivity

theorem algebraic_scale (hl : Law T 1 false) : Coefficient T 0 := by
  obtain ⟨C,hC,hu⟩ := hl.upper
  intro mark
  rw [Nat.cast_zero,tendsto_order]
  refine ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [nonneg T mark] with k hk
    exact ha.trans_le hk
  filter_upwards [scale,loglog_top.eventually (eventually_gt_atTop (C/a))] with k hh h
  obtain ⟨hk,hl,hll,hw,_⟩ := hh
  obtain ⟨A,h₀,h₁,hA,he⟩ := hu k hk
  simp only [factor,Bool.false_eq_true,↓reduceIte,pow_one,mul_one] at he
  have hh := minimum_le hA h₀ h₁ T (mark k)
  have hp : 0<(k:ℝ) := by positivity
  have hn : 0<log (log k) := zero_lt_one.trans_le hll
  rw [div_lt_iff₀ (by positivity)]
  refine lt_of_le_of_lt ((mul_le_mul (Nat.cast_le.mpr hh) hw
    (zero_le_one.trans hl) (by positivity)).trans he) ?_
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp h) hp]


end Strip

end Levels

end ComplexGap

end Directions.Critical
