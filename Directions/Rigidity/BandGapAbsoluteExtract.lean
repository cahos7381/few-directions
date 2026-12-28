module

public import Directions.Rigidity.BandGapAbsoluteArc

/-!
# Angular absolute continuity and zero one-dimensional density in either cloud
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal
open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α B : ℝ}
variable {γ : Measure ℝ} {κ : ℂ × ℝ → Measure ℂ} {p : ℂ}
variable {φ : ℕ → ℕ} {F : ℕ → PlaneMap}



/-- Absolute continuity concerns the active part of the limiting direction law.
The regularity of the point measure is zero one-dimensional density. -/
structure AngularAbsolute (μ Λ : Measure ℂ) : Prop where
  slope : activeSlopes μ Λ ≪ volume
  arc : active μ Λ ≪ arcLength
  pair : pairSlopes μ ≪ volume
  pairs : pairAngles μ ≪ arcLength
  projected : ∀ p ∈ live μ, μ.map (Directions.slope p) ≪ volume
  observed : ∀ p ∈ live μ, visible μ p ≪ arcLength
  zero : ∀ᵐ p ∂μ, ZeroLineDensity μ p

theorem slope_absolute [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ha : AngularControl Q μ Λ) (hs : SlopeControl μ (activeSlopes μ Λ) κ)
    (hd : XDiffuse μ) (hn : NoReconstruction μ) (hb : ∀ᵐ p ∂μ, ‖p‖ ≤ B) :
    AngularAbsolute μ Λ := by
  have h := control_absolute hs hd hb
  have hc := active_arc_absolute ha h
  exact ⟨h,hc,(Measure.absolutelyContinuous_of_le hs.dominated).trans h,
    (Measure.absolutelyContinuous_of_le ha.dominated).trans hc,
    fun p hp => (Measure.absolutelyContinuous_of_le (hs.support p hp)).trans h,
    fun p hp => (Measure.absolutelyContinuous_of_le (ha.all p hp)).trans hc,
    chart_zero_line hs hd hn h⟩

theorem sharp_absolute (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    AngularAbsolute μ Λ := by
  have := h.probability
  have := h.diffuse
  obtain ⟨κ,hs⟩ := sharp_slope_control h ha
  exact slope_absolute ha hs (x_diffuse_of_ray_null h.line) h.graph h.cloud.compact

theorem affine_absolute (h : AffineCloud Q φ F μ C α)
    (ha : AngularControl (moved Q φ F) μ Λ) : AngularAbsolute μ Λ := by
  have := h.probability
  have := h.diffuse
  obtain ⟨κ,hs⟩ := affine_slope_control h ha
  exact slope_absolute ha hs (x_diffuse_of_ray_null h.line) h.graph h.cloud.compact

end BandGap

end Directions
