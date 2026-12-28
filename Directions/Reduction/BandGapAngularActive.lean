module

public import Directions.Reduction.BandGapAngularPart

/-!
# The active law is equivalent to the pair law and dominates every support observer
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

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

theorem active_visibility [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsFiniteMeasure Λ]
    (h : ∀ p ∈ live μ, visible μ p ≤ Λ) :
    ∀ p ∈ live μ, visible μ p ≤ active μ Λ := by
  have := isFiniteMeasure_of_le Λ (active_le (μ := μ))
  exact fun _ hp => visible_extend (active_visible_ae h) hp

theorem active_pair [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsFiniteMeasure Λ]
    (h : ∀ p ∈ live μ, visible μ p ≤ Λ) : pairAngles μ ≤ active μ Λ :=
  pair_dominated (active_visibility h)

theorem active_diffuse [IsFiniteMeasure μ] (h : ∀ p d, μ (rayLine p d) = 0) :
    NullSingletonClass (active μ Λ) := by
  refine ⟨fun d => ?_⟩
  exact active_ac μ Λ ((pair_diffuse h).measure_singleton d)

theorem active_mass [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsFiniteMeasure Λ]
    (h : ∀ p ∈ live μ, visible μ p ≤ Λ) :
    1 ≤ (active μ Λ).real Set.univ ∧ (active μ Λ).real Set.univ ≤ Λ.real Set.univ := by
  have := isFiniteMeasure_of_le Λ (active_le (μ := μ))
  have hv := active_pair h Set.univ
  have := pair_probability (μ := μ)
  rw [measure_univ] at hv
  exact ⟨by simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top _ _) hv,
    ENNReal.toReal_mono (measure_ne_top _ _) (active_le (μ := μ) Set.univ)⟩

theorem active_unit [IsProbabilityMeasure μ] [IsFiniteMeasure Λ]
    (h : ∀ᵐ d ∂Λ, ‖d‖ = 1) : ∀ᵐ d ∂active μ Λ, ‖d‖ = 1 :=
  ((Measure.absolutelyContinuous_of_le (active_le (μ := μ))).ae_le) h

end BandGap

end Directions
