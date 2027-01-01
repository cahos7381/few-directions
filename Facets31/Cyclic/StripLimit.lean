/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}
variable {V : Finset ℂ}
theorem ChartData.algebraic (h : ChartData T p z V) (hi : IsAlgebraic ℚ (p.2/z.2))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess T k (mark k):ℝ)*log k/k) atTop
      (nhds (rank T p z V*log (weightedMass (p.2/z.2)))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2,h.algebraic_lower hi ha] with k hk hh
    obtain ⟨A,⟨hA,_⟩,he⟩ := minimum_attained T hk (mark k)
    rw [←he]
    exact hh A hA
  intro b hb
  filter_upwards [eventually_ge_atTop 1,h.algebraic_upper hi hb {0,1}] with k hk hh
  obtain ⟨A,hw,ha,hu⟩ := hh
  have hl : 0≤log k := log_nonneg (by exact_mod_cast hk)
  have hc := minimum_le ha (hw (by simp)) (hw (by simp)) T (mark k)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hl) (by positivity)) hu

theorem ChartData.transcendental (h : ChartData T p z V) (hn : ¬Flat T) (ht : Transcendental ℚ (p.2/z.2))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess T k (mark k):ℝ)*log k/((k:ℝ)*log (log k)))
      atTop (nhds (rank T p z V:ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2,h.transcendental_lower hn ht ha] with k hk hh
    obtain ⟨A,⟨hA,_⟩,he⟩ := minimum_attained T hk (mark k)
    rw [←he]
    exact hh A hA
  intro b hb
  obtain ⟨C,hC,hh⟩ := h.universal
  have hd := sub_pos.mpr hb
  filter_upwards [eventually_ge_atTop 1,hh {0,1},
    loglog_top.eventually (eventually_gt_atTop (C/(b-rank T p z V)))] with k hk hu hl
  obtain ⟨A,hw,ha,hu⟩ := hu
  have hn : 0≤log k := log_nonneg (by exact_mod_cast hk)
  have hl' : 0<log (log k) := lt_trans (by positivity) hl
  have hc := minimum_le ha (hw (by simp)) (hw (by simp)) T (mark k)
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hn).trans hu)
  rw [mul_left_comm b]
  exact mul_lt_mul_of_pos_left (by linarith only [(div_lt_iff₀ hd).mp hl]) (by positivity)

end Strip

end Levels

end ComplexGap

end Directions.Critical
