module

public import Directions.Reduction.Trace27Cone

/-!
# From angular derivatives to all observers on a line
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter Set Trace Slab
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {ν Λ γ : Measure ℝ} {s b k l R : ℝ}

theorem jamison_slice_cone [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (ho : OrdinarySlice ρ s b γ) (hp : HorizontalBound ρ R) (a : ℝ) :
    Tendsto (fun h => h⁻¹ * coneMass ρ s b a h) (𝓝[>] 0)
      (𝓝 (2 * ∫ x, |x-a| ∂γ)) :=
  cone_limit ho hp (ordinary_box ho hp) a

theorem jamison_ray_cone [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ) (hl : DensityAt Λ s l)
    (h₀ : NoCenterLines ρ) (ht : RayData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k)
    (hp : HorizontalBound ρ R) :
    Integrable (fun x : ℝ => |x|⁻¹) ν ∧ OrdinarySlice ρ s 0 (radial k ν) ∧
    ∀ a : ℝ, Tendsto (fun h => h⁻¹ * coneMass ρ s 0 a h) (𝓝[>] 0)
      (𝓝 (2 * ∫ x, |x-a| ∂(radial k ν))) := by
  obtain ⟨hi,hg⟩ := ray_trace ho hs hl h₀ ht hz hk
  have : IsFiniteMeasure (radial k ν) := radial_finite hi
  exact ⟨hi,hg,fun a => jamison_slice_cone hg hp a⟩

end Directions
