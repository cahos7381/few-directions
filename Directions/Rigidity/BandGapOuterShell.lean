module

public import Directions.Rigidity.BandGapOuterIntegral

/-!
# Charging a small angular window to the outer neighborhood of a closed set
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


def gapDist (G : Set ℝ) (v : ℝ) := infDist v G

def outerShell (G : Set ℝ) (D : ℝ) :=
  {w : ℝ | 0 < gapDist G w ∧ gapDist G w ≤ 2*D}

def gapMass (γ : Measure ℝ) (G : Set ℝ) (D : ℝ) :=
  boxMass (γ.restrict (outerShell G D)) (gapDist G) (fun w => (gapDist G w)⁻¹)

theorem gap_dist_continuous (G : Set ℝ) : Continuous (gapDist G) :=
  continuous_infDist_pt G

theorem outer_shell_measurable (G : Set ℝ) (D : ℝ) : MeasurableSet (outerShell G D) :=
  (measurableSet_lt measurable_const (gap_dist_continuous G).measurable).inter
    (measurableSet_le (gap_dist_continuous G).measurable measurable_const)

theorem gap_mass_measurable (γ : Measure ℝ) [IsFiniteMeasure γ] (G : Set ℝ) (D : ℝ) :
    Measurable (gapMass γ G D) :=
  box_mass_measurable _ (gap_dist_continuous G).measurable
    (gap_dist_continuous G).measurable.inv

theorem gap_mass_integral (γ : Measure ℝ) [IsFiniteMeasure γ] (G : Set ℝ) (D : ℝ) :
    (∫⁻ v, gapMass γ G D v ∂volume) ≤ ENNReal.ofReal 2 * γ (outerShell G D) := by
  have h := normalized_window_integral (γ.restrict (outerShell G D))
    (gap_dist_continuous G).measurable (fun _ => infDist_nonneg)
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  exact h

theorem gap_dist_nearby (hd : 0 < gapDist G v) (hu : gapDist G v ≤ D)
    (hw : w ∈ closedBall v (gapDist G v/2)) :
    w ∈ outerShell G D ∧ dist v w ≤ gapDist G w ∧ gapDist G w ≤ 2*gapDist G v := by
  have h₁ : gapDist G v ≤ gapDist G w + dist v w := infDist_le_infDist_add_dist
  have h₂ : gapDist G w ≤ gapDist G v + dist w v := infDist_le_infDist_add_dist
  rw [mem_closedBall,dist_comm w v] at hw
  rw [dist_comm w v] at h₂
  unfold outerShell
  simp only [Set.mem_ofPred_eq]
  constructor <;> constructor <;> linarith

end BandGap

end Directions
