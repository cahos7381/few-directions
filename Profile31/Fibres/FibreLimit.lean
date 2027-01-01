/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreMin

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! The leading constant is exactly one, even for varying transcendental parameters. -/

open Real

theorem normalized_lower :
    Tendsto (fun k : ℕ => 1 - (log (log (log k))+2)/log (log k)) atTop (nhds 1) := by
  have ha : Tendsto (fun k : ℕ => log (log (log k))/log (log k)) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp loglog_top
  have hb : Tendsto (fun k : ℕ => 2/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop loglog_top
  simpa only [add_div,add_zero,sub_zero] using (ha.add hb).const_sub 1

theorem normalized_upper :
    Tendsto (fun k : ℕ => 1 + 2/log (log k)) atTop (nhds 1) := by
  have hb : Tendsto (fun k : ℕ => 2/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop loglog_top
  simpa only [add_zero] using hb.const_add 1

theorem varying_limit (q : ℕ → ℂ) (hq : ∀ᶠ k in atTop, 1<‖q k‖ ∧ Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => relative (triangle (q k)) k (mark k)) atTop (nhds 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' normalized_lower normalized_upper
  · filter_upwards [uniform_interval,hq] with k hk ht
    exact (hk _ ht.1 ht.2 _).1
  filter_upwards [uniform_interval,hq] with k hk ht
  exact (hk _ ht.1 ht.2 _).2

theorem fixed_limit {q : ℂ} (hq : 1<‖q‖) (ht : Transcendental ℚ q) (mark : Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle q) k mark:ℝ) * log k /
      ((k:ℝ)*log (log k))) atTop (nhds 1) :=
  varying_limit (fun _ => q) (Eventually.of_forall fun _ => ⟨hq,ht⟩) (fun _ => mark)

end Fibres

end ComplexGap

end Directions.Critical
