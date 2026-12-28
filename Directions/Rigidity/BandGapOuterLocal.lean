module

public import Directions.Rigidity.BandGapOuterShell

/-!
# Pointwise domination by the normalized outer-shell kernel
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {γ β ν : Measure ℝ} {v w r s t u c d D ε K : ℝ}
variable {G : Set ℝ} {R H : ℝ → ℝ}


theorem gap_mass_lower (γ : Measure ℝ) (hd : 0 < gapDist G v) (hu : gapDist G v ≤ D) :
    ENNReal.ofReal (2*gapDist G v)⁻¹ * γ (closedBall v (gapDist G v/2)) ≤
      gapMass γ G D v := by
  let B := closedBall v (gapDist G v/2)
  have hb : B ⊆ outerShell G D := fun _ hw => (gap_dist_nearby hd hu hw).1
  have he : (γ.restrict (outerShell G D)) B = γ B := by
    rw [Measure.restrict_apply measurableSet_closedBall,Set.inter_eq_self_of_subset_left hb]
  change _ * γ B ≤ _
  rw [← he,← setLIntegral_const]
  rw [← lintegral_indicator (show MeasurableSet B from measurableSet_closedBall)]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ B
  case neg => rw [Set.indicator_of_notMem hw]; exact bot_le
  rw [Set.indicator_of_mem hw]
  obtain ⟨hs,hh,h₂⟩ := gap_dist_nearby hd hu hw
  rw [boxWeight,ite_eq_left hh]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_div] using one_div_le_one_div_of_le hs.1 h₂)

theorem gap_term_bound (γ : Measure ℝ) [IsFiniteMeasure γ]
    (hd : 0 < gapDist G v) (hu : gapDist G v ≤ D) (hk : 0 ≤ K) :
    ENNReal.ofReal (K * D / gapDist G v * window γ v (gapDist G v/2)) ≤
      ENNReal.ofReal (2*K*D) * gapMass γ G D v := by
  have hD := hd.trans_le hu
  refine le_trans ?_ (mul_le_mul_right (gap_mass_lower γ hd hu) _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),Real.closedBall_eq_Icc,
    ENNReal.ofReal_mul (by positivity),window,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [show 2*K*D*(2*gapDist G v)⁻¹ = K*D/gapDist G v by field_simp]

end BandGap

end Directions
