/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCFreeLower
public import Profile31.LCUniversal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! The translation frame and multiplier can both vary with the cardinality. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

open Fibres Real

theorem free_comparison (d L : ℕ) :
    Tendsto (fun k : ℕ => (d:ℝ)*(1-(log (log (log k))+freeError d L)/log (log k)))
    atTop (nhds (d:ℝ)) := by
  have ha : Tendsto (fun k : ℕ => log (log (log k))/log (log k)) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp loglog_top
  have hb : Tendsto (fun k : ℕ => freeError d L/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop loglog_top
  simpa only [add_div,add_zero,sub_zero,mul_one] using ((ha.add hb).const_sub 1).const_mul (d:ℝ)

theorem free_lower {a : ℝ} {L : ℕ} (hd : 1≤d) (hL : 1≤L) (ha : a < d) :
    ∀ᶠ k : ℕ in atTop, ∀ {A : Finset ℂ} {e : ℕ} {q : ℂ} {v : Fin d → ℂ}, A.card=k →
      Transcendental ℚ q → Action A e q → LinearIndependent ℚ⟮q⟯ v →
      (∀ i, Step A (L*e) (v i)) → a < (e:ℝ)*log k/((k:ℝ)*log (log k)) := by
  filter_upwards [eventually_ge_atTop 2, loglog_top.eventually (eventually_ge_atTop 1),
    (free_comparison d L).eventually (lt_mem_nhds ha)] with k hk hl hc A e q v hA ht hm hv hs
  have hh := free_invert hd hL (A:=A) (by omega) (by rwa [hA]) ht hv hm hs
  rw [hA] at hh
  have hp : 0<log (log k) := zero_lt_one.trans_le hl
  apply hc.trans_le
  rw [le_div_iff₀ (by positivity)]
  convert hh using 1
  field_simp
  ring

end LocalSize

end ComplexGap

end Directions.Critical
