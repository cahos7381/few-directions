module

public import Directions.Reduction.BandGapAngularExtension
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Removing the angular part singular to the pair law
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

/-- The absolutely continuous part of the direction law with respect to the pair law. -/
def active (μ Λ : Measure ℂ) :=
  (pairAngles μ).withDensity (Λ.rnDeriv (pairAngles μ))

theorem active_ac (μ Λ : Measure ℂ) : active μ Λ ≪ pairAngles μ :=
  withDensity_absolutelyContinuous _ _

theorem law_decomposition [IsProbabilityMeasure μ] [IsFiniteMeasure Λ] :
    Λ = Λ.singularPart (pairAngles μ) + active μ Λ := by
  have := pair_probability (μ := μ)
  exact Measure.haveLebesgueDecomposition_add _ _

theorem active_le [IsProbabilityMeasure μ] [IsFiniteMeasure Λ] : active μ Λ ≤ Λ :=
  (Measure.le_add_left le_rfl).trans (law_decomposition (μ := μ) (Λ := Λ)).symm.le

theorem pair_full_visible [IsProbabilityMeasure μ] {A : Set ℂ}
    (ha : MeasurableSet A) (h : pairAngles μ Aᶜ = 0) :
    ∀ᵐ p ∂μ, ∀ᵐ d ∂visible μ p, d ∈ A := by
  have hh : ∀ᵐ d ∂pairAngles μ, d ∈ A := mem_ae_iff.mpr h
  have he := (ae_map_iff pair_measurable.aemeasurable ha).mp hh
  exact (Measure.ae_ae_of_ae_prod he).mono fun p hp =>
    (ae_map_iff (visible_measurable p).aemeasurable ha).mpr hp

theorem active_visible_ae [IsProbabilityMeasure μ] [IsFiniteMeasure Λ]
    (h : ∀ p ∈ live μ, visible μ p ≤ Λ) :
    ∀ᵐ p ∂μ, visible μ p ≤ active μ Λ := by
  have hs := Measure.mutuallySingular_singularPart Λ (pairAngles μ)
  have ht := pair_full_visible hs.measurableSet_nullSet hs.measure_compl_nullSet
  filter_upwards [ht,live_ae μ] with p hp hv
  refine Measure.le_iff.mpr fun B hb => ?_
  rw [← Measure.restrict_eq_self_of_ae_mem hp, Measure.restrict_apply hb]
  refine (h p hv (B ∩ hs.nullSet)).trans ?_
  have he := congrArg (fun ρ : Measure ℂ => ρ (B ∩ hs.nullSet))
    (law_decomposition (μ := μ) (Λ := Λ))
  rw [he, _root_.add_apply, measure_mono_null Set.inter_subset_right hs.measure_nullSet, zero_add]
  exact measure_mono Set.inter_subset_left

end BandGap

end Directions
