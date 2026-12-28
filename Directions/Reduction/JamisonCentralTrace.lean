module

public import Directions.Reduction.Trace27Center

/-!
# From a minimum of all elliptic logarithmic potentials to a median on a ray
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Trace Slab

variable {ρ : Measure (ℝ × ℝ)} {ν Λ : Measure ℝ} {s k l R : ℝ}

theorem jamison_central_trace [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    (hw : PlaneScreen ρ Λ) (hv : ObservationBound ρ Λ) (hl : DensityAt Λ s l)
    (h₀ : NoCenterLines ρ) (ht : RayData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k)
    (hp : HorizontalBound ρ R) (hm : MatrixMinimum ρ) :
    IsFiniteMeasure (radial k ν) ∧ NullSingletonClass (radial k ν) ∧
      InBox (radial k ν) R ∧ OrdinarySlice ρ s 0 (radial k ν) ∧
      MinAtZero (radial k ν) ∧ radius (radial k ν) = k ∧
      Integrable (fun x : ℝ => |x|⁻¹) ν :=
  central_trace hw hv hl h₀ ht hz hk hp (hm.scaled s)

end Directions
