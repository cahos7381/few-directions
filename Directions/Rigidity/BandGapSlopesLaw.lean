module

public import Directions.Rigidity.BandGapDifferentiateProduct

/-!
# Joint disintegration over observers and real slopes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}


def slopeData (e : ℂ × ℂ) := (e.1,slope e.1 e.2)

def slopeObservation (e : ℂ × ℂ) := (slopeData e,e.2)

theorem slope_data_measurable : Measurable slopeData :=
  measurable_fst.prodMk slope_joint_measurable

theorem slope_observation_measurable : Measurable slopeObservation :=
  slope_data_measurable.prodMk measurable_snd

/-- Conditional target measures with reference measure given by the independent
observer and angle measures. The conditionals need not be probabilities. -/
structure SlopeLaw (μ : Measure ℂ) (γ : Measure ℝ)
    (κ : ℂ × ℝ → Measure ℂ) : Prop where
  finite : ∀ u, IsFiniteMeasure (κ u)
  sections : ∀ E : Set ((ℂ × ℝ) × ℂ), MeasurableSet E →
    Measurable (fun u => κ u (Prod.mk u ⁻¹' E))
  disintegrate : ∀ E : Set ((ℂ × ℝ) × ℂ), MeasurableSet E →
    μ.prod μ (slopeObservation ⁻¹' E) = ∫⁻ u, κ u (Prod.mk u ⁻¹' E) ∂μ.prod γ

theorem slope_law_measurable (h : SlopeLaw μ γ κ) : Measurable κ := by
  apply Measure.measurable_of_measurable_coe
  intro B hb
  exact h.sections (Prod.snd ⁻¹' B) (measurable_snd hb)

theorem slope_law_product (h : SlopeLaw μ γ κ) {U : Set (ℂ × ℝ)} {B : Set ℂ}
    (hu : MeasurableSet U) (hb : MeasurableSet B) :
    μ.prod μ (slopeObservation ⁻¹' (U ×ˢ B)) = ∫⁻ u in U, κ u B ∂μ.prod γ := by
  rw [h.disintegrate _ (hu.prod hb),← lintegral_indicator hu]
  refine lintegral_congr fun u => ?_
  by_cases he : u ∈ U
  · simp [he,Set.preimage]
  simp [he,Set.preimage]

end BandGap

end Directions
