module

public import Directions.Rigidity.Trace27AnglePair

/-!
# Angular incidence vanishes on every null set of intercepts
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}

theorem one_fraction (μ : Measure ℂ) : Fraction μ (fun _ => 1) :=
  ⟨measurable_const,ae_of_all _ fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem null_level (hd : AngularData μ s C 𝒜 R)
    (he : Corresponds μ C R (edgeAt μ o H s))
    (N : Set ℝ) (hn : MeasurableSet N) (hz : volume N = 0) :
    rowPair μ C R (mark (projection s ⁻¹' N)) (fun _ => 1) = 0 := by
  have ha : ∀ᵐ t : ℝ, t + projection s o ∉ N := by
    have h := (measurePreserving_add_right volume (projection s o)).preimage_null hz
    exact ae_iff.mpr (by simpa [preimage] using h)
  have hf := fraction_mark (μ := μ) (projection_meas s hn)
  have hg := one_fraction μ
  refine le_antisymm (ENNReal.ofReal_eq_zero.mp ?_) (rowPair_nonneg hd hf hg)
  rw [← cost_integral he hf hg,← lintegral_zero (μ := volume) (α := ℝ)]
  apply lintegral_congr_ae
  filter_upwards [ha] with t ht
  simp [cost,weightAt,mark,projection_point,ht]

theorem null_level_ae [IsFiniteMeasure σ] (hr : 0 ≤ H)
    (hp : HorizontalBound (centered μ o) H) (ho : ObservationBound (centered μ o) σ) :
    ∀ᵐ s,∀ {C 𝒜 R},AngularData μ s C 𝒜 R →
      ∀ N,MeasurableSet N → volume N = 0 →
        rowPair μ C R (mark (projection s ⁻¹' N)) (fun _ => 1) = 0 :=
  (corresponds_ae hr hp ho).mono fun _ h _ _ _ hd => null_level hd (h hd)

end LayerBridge

end Trace
end Directions
