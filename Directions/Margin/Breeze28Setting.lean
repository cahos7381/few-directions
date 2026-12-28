module

public import Directions.Margin.Breeze28Axis
public import Directions.JamisonSharpRigidity

/-!
# The moving-intercept hypotheses for an oriented residual
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Breeze

open Filter MeasureTheory Set Mantle Plex Frost Orchard Mast
open Sail Trace Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
open scoped Classical Topology
variable {μ Λ : Measure ℂ} {Q : ℕ → Finset ℂ} {C α : ℝ}

open Kinetic

theorem surface (h : Sift.Retained Q μ C α) (hz : ∀ᵐ p ∂μ, ZeroLineDensity μ p) :
    SurfaceClear μ := by
  have := h.probability
  refine jamison_clear_levels μ C α 512 h.cloud.pos h.cloud.exponent
    (by norm_num) h.cloud.compact ?_ hz
  intro z r hr
  simpa only [Metric.ball,dist_eq_norm] using h.cloud.limit_disk hr z

theorem setting (h : Sift.Retained Q μ C α) (hl : ArcLimit Q Λ)
    (hn : ∀ᵐ d ∂Λ, d ≠ -1) :
    ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧ Setting (centered μ 0) (chartLaw Λ) γ 512 := by
  have := h.probability
  have := hl.finite
  obtain ⟨hz,γ,hγ,ha,hb,ho⟩ := Sift.retained_density h hl.weak hl.unit
  have hc := surface h hz
  have hv := axis_noLines h.line 0
  refine ⟨γ,hγ,by norm_num,?_,vertical h,hv.vertical,hv.oblique,ha,hb,ho,?_,?_,?_⟩
  · simpa [SampleScreen.radius] using Sift.retained_bound h 0
  · intro a
    rw [shifted]
    exact Sift.retained_screen h hl.weak _
  · intro a
    rw [shifted]
    exact Sift.retained_observation h hl.weak _
  · intro a
    rw [shifted,← radius_shift a]
    exact cut_input h hl hn hc _

end BandGap.Breeze

end Directions
