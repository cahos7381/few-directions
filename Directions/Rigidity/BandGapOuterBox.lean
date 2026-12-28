module

public import Directions.Rigidity.BandGapChartExtract

/-!
# Integration of variable-radius angular windows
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


def boxWeight (R H : ℝ → ℝ) (v w : ℝ) : ENNReal :=
  if dist v w ≤ R w then ENNReal.ofReal (H w) else 0

def boxMass (γ : Measure ℝ) (R H : ℝ → ℝ) (v : ℝ) :=
  ∫⁻ w, boxWeight R H v w ∂γ

theorem box_weight_measurable (hr : Measurable R) (hh : Measurable H) :
    Measurable (Function.uncurry (boxWeight R H)) := by
  exact Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd)
    (hr.comp measurable_snd)) (hh.comp measurable_snd).ennreal_ofReal measurable_const

theorem box_mass_measurable (γ : Measure ℝ) [IsFiniteMeasure γ]
    (hr : Measurable R) (hh : Measurable H) :
    Measurable (boxMass γ R H) :=
  (box_weight_measurable hr hh).lintegral_prod_right

theorem box_mass_const (γ : Measure ℝ) (r v : ℝ) :
    boxMass γ (fun _ => r) (fun _ => 1) v = γ (closedBall v r) := by
  have he : boxWeight (fun _ => r) (fun _ => 1) v =
      (closedBall v r).indicator (fun _ => (1:ENNReal)) := by
    funext w
    simp only [boxWeight,ENNReal.ofReal_one,Set.indicator,mem_closedBall,dist_comm v w]
  rw [boxMass,he,lintegral_indicator measurableSet_closedBall,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,one_mul]

theorem box_weight_integral (R H : ℝ → ℝ) (w : ℝ) :
    (∫⁻ v, boxWeight R H v w ∂volume) =
      ENNReal.ofReal (H w) * ENNReal.ofReal (2*R w) := by
  have he : (fun v => boxWeight R H v w) =
      (closedBall w (R w)).indicator (fun _ => ENNReal.ofReal (H w)) := by
    funext v
    simp only [boxWeight,Set.indicator,mem_closedBall]
  rw [he,lintegral_indicator measurableSet_closedBall,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_closedBall]

end BandGap

end Directions
