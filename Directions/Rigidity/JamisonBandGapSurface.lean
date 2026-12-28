module

public import Directions.Rigidity.BandGapSurfaceLevel

/-!
# Reduction to level sets for intrinsic planar log potentials
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ρ : Measure ℂ} {C α B D r : ℝ} {v x y z : ℂ} {F : ℂ → ℂ}

theorem jamison_band_surface_regular [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (z : ℂ) : LogRegular μ z :=
  plane_regular h ha hb z

theorem jamison_band_surface_continuous [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) : Continuous (planeLog μ) :=
  plane_log_continuous h ha hb

theorem jamison_band_surface_project [IsFiniteMeasure μ] (ha : 0 < α) (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B)
    (hp : ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ.real (Metric.ball z r) ≤ C * (2*r)^α)
    (hz : ∀ᵐ z ∂μ, ZeroLineDensity μ z) (h : ρ ≤ μ + μ + μ) (hv : v.im ≠ 0) :
    SurfaceData (ρ.map (Plex.project v)) :=
  projected_data ha hb hp hz h hv

theorem jamison_band_surface_clear [IsFiniteMeasure μ] (h : PlanePrinciple)
    (ha : 0 < α) (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B)
    (hp : ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ.real (Metric.ball z r) ≤ C * (2*r)^α)
    (hz : ∀ᵐ z ∂μ, ZeroLineDensity μ z) : Orchard.SurfaceClear μ :=
  surface_clear_of_plane h ha hb hp hz

theorem jamison_band_surface_level (hp : PlanePrinciple) : Mast.LevelPrinciple :=
  level_of_plane hp

end Directions
