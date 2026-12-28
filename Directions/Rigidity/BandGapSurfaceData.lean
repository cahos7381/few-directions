module

public import Directions.Rigidity.BandGapJensenControl

/-!
# Projected data and an intrinsic level principle for planar logarithmic potentials
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ρ : Measure ℂ} {C α B D r : ℝ} {v x y z : ℂ} {F : ℂ → ℂ}


/-- The projected data required for the potential-theoretic level principle. -/
structure SurfaceData (ν : Measure ℂ) : Prop where
  finite : IsFiniteMeasure ν
  bounded : ∃ B : ℝ, ∀ᵐ z ∂ν, ‖z‖ ≤ B
  length : LengthDiffuse ν
  regular : ∀ z, LogRegular ν z
  continuous : Continuous (planeLog ν)

/-- Only planar measures, with neither point samples nor projective parameters. -/
def PlanePrinciple : Prop :=
  ∀ ν : Measure ℂ, SurfaceData ν → ∀ F : ℂ → ℂ,
    (∀ z ∈ live ν, AnalyticAt ℂ F z) → ∀ c : ℝ,
    ∀ᵐ z ∂ν, planeLog ν z - (F z).re ≠ c

/-- Pointwise power control for arbitrary planar measures. -/
def PlanePower (μ : Measure ℂ) (C α : ℝ) :=
  ∀ z : ℂ, Frost.SmallBalls μ (fun w => ‖z-w‖) C α

end BandGap

end Directions
