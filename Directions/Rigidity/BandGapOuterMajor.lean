module

public import Directions.Rigidity.BandGapOuterLocal

/-!
# Converting the local projection-window estimate into an integrated upper bound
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


def GapEstimate (β γ : Measure ℝ) (G : Set ℝ) (c K ε D : ℝ) :=
  ∀ v : ℝ, 0 < gapDist G v → gapDist G v ≤ D →
    window β v (c*D) ≤
      K * D / gapDist G v * window γ v (gapDist G v/2) + ε * window γ v D

theorem outside_gap_zero (hb : ∀ᵐ w ∂β, w ∈ G) (hu : D < gapDist G v)
    (hc : c ≤ 1) (hd : 0 < D) : β (closedBall v (c*D)) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp hb)
  intro w hw hm
  have he : gapDist G v ≤ dist v w := infDist_le_dist_of_mem hm
  rw [mem_closedBall,dist_comm] at hw
  exact hu.not_ge ((he.trans hw).trans (mul_le_of_le_one_left hd.le hc))

theorem window_of_real (γ : Measure ℝ) [IsFiniteMeasure γ] (v r : ℝ) :
    ENNReal.ofReal (window γ v r) = γ (closedBall v r) := by
  rw [window,measureReal_def,Real.closedBall_eq_Icc,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem gap_majorize [IsFiniteMeasure γ] [IsFiniteMeasure β]
    (hg : IsClosed G) (hn : G.Nonempty) (hz : volume G = 0)
    (hb : ∀ᵐ w ∂β, w ∈ G) (hc : c ≤ 1) (hd : 0 < D)
    (hk : 0 ≤ K) (he : 0 ≤ ε) (hx : GapEstimate β γ G c K ε D) :
    ∀ᵐ v ∂volume, β (closedBall v (c*D)) ≤
      ENNReal.ofReal (2*K*D) * gapMass γ G D v +
      ENNReal.ofReal ε * γ (closedBall v D) := by
  have h₀ : ∀ᵐ v ∂volume, v ∉ G := by simp only [ae_iff,not_not]; exact hz
  filter_upwards [h₀] with v hv
  rcases le_or_gt (gapDist G v) D with hu|hu
  · have hp : 0 < gapDist G v := (hg.notMem_iff_infDist_pos hn).mp hv
    rw [← window_of_real β]
    refine le_trans (ENNReal.ofReal_le_ofReal (hx v hp hu)) ?_
    refine le_trans ENNReal.ofReal_add_le ?_
    rw [ENNReal.ofReal_mul he,window_of_real]
    exact add_le_add_left (gap_term_bound γ hp hu hk) _
  rw [outside_gap_zero hb hu hc hd]
  exact bot_le

end BandGap

end Directions
