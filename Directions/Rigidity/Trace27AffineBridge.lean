module

public import Directions.Reduction.Trace27SharpBridge

/-!
# The direction-law obstruction for AffineCloud without the strict sharp hypotheses
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap CutKernel
open scoped Topology Classical

variable {P : ℕ → Finset ℂ} {φ : ℕ → ℕ} {F : ℕ → PlaneMap}
    {μ Λ : Measure ℂ} {C α : ℝ}

theorem affine_observation (h : AffineCloud P φ F μ C α)
    (hl : DirectionLaw (moved P φ F) Λ) (o : ℂ) :
    ObservationBound (centered μ o) (chartLaw Λ) := by
  have := h.probability
  have := hl.finite
  have hn := axis_noLines h.line o
  exact sample_observation h.nonempty (cloud_sequence h) (label_upper h.regular hl)
    (mask_sample h.limit h.nonempty hn) hn

theorem affine_screen (h : AffineCloud P φ F μ C α)
    (hl : DirectionLaw (moved P φ F) Λ) (o : ℂ) :
    PlaneScreen (centered μ o) (chartLaw Λ) := by
  have := hl.finite
  exact cloud_screen h (label_upper h.regular hl) o

theorem affine_singularity (h : AffineCloud P φ F μ C α)
    (hl : DirectionLaw (moved P φ F) Λ)
    (o : ℂ) (hc : Λ ≤ ENNReal.ofReal (3/2) • BandGap.visible μ o)
    (hm : MatrixMinimum (centered μ o))
    (ht : CutInput (centered μ o) (chartLaw Λ) univ (radius o)) :
    chartLaw Λ ⟂ₘ volume := by
  have := h.probability
  have := hl.finite
  exact cloud_singularity h (label_upper h.regular hl) o
    (affine_observation h hl o) hm (radial_inequality h.line o hc) ht

theorem affine_contradiction (h : AffineCloud P φ F μ C α)
    (hl : DirectionLaw (moved P φ F) Λ)
    (o : ℂ) (hc : Λ ≤ ENNReal.ofReal (3/2) • BandGap.visible μ o)
    (hm : MatrixMinimum (centered μ o))
    (ht : CutInput (centered μ o) (chartLaw Λ) univ (radius o))
    (hn : ¬ chartLaw Λ ⟂ₘ volume) : False :=
  hn (affine_singularity h hl o hc hm ht)

end SampleScreen

end Trace
end Directions
