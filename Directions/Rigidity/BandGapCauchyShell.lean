module

public import Directions.Rigidity.BandGapJensenControl

/-!
# Local one-dimensional density estimates pass to all scales on a restricted ball
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


/-- Uniform linear bound only up to a specified positive radius. -/
def lightUntil (μ : Measure ℂ) (z : ℂ) (A R : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ R → μ.real (closedBall z s) ≤ A * s

theorem light_eventually (hz : ZeroLineDensity μ z) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ lightUntil μ z ε R := by
  obtain ⟨R,hR,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hz.eventually (gt_mem_nhds he))
  refine ⟨R,hR,fun s hs hs' => ?_⟩
  exact ((div_lt_iff₀ hs).mp (hu ⟨hs,hs'⟩)).le

theorem light_restrict [IsFiniteMeasure μ] (h : lightUntil μ z A R)
    (hA : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ R) :
    Frost.SmallBalls (μ.restrict (closedBall z r)) (fun w => ‖z-w‖) A 1 := by
  intro t ht
  rw [Real.rpow_one,measureReal_def,Measure.restrict_apply'
    measurableSet_closedBall,← measureReal_def]
  rcases le_total t r with hh|hh
  · apply le_trans _ (h t ht (hh.trans hr'))
    refine measureReal_mono ?_
    intro w hw
    rw [mem_closedBall,dist_eq_norm']
    exact (show ‖z-w‖ < t from hw.1).le
  · exact (measureReal_mono Set.inter_subset_right).trans
      ((h r hr hr').trans (mul_le_mul_of_nonneg_left hh hA))

end BandGap

end Directions
