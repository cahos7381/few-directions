module

public import Directions.Reduction.BandGapTangentAtomless

/-!
# The conditional probability given the observer and direction has zero point masses
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

open TopologicalSpace

variable {κ : (ℂ × ℂ) → Measure ℂ} {ν : Measure (ℂ × ℂ)} {θ : ENNReal}

/-- Disintegrating the target endpoint given the observer and direction.
Measured sections and their integration are stated directly, so the statement
applies to any choice of a regular conditional law. -/
structure ViewLaw (μ : Measure ℂ) (ν : Measure (ℂ × ℂ))
    (κ : (ℂ × ℂ) → Measure ℂ) : Prop where
  finite : ∀ u, IsFiniteMeasure (κ u)
  sections : ∀ E : Set ((ℂ × ℂ) × ℂ), MeasurableSet E →
    Measurable (fun u => κ u (Prod.mk u ⁻¹' E))
  disintegrate : ∀ E : Set ((ℂ × ℂ) × ℂ), MeasurableSet E →
    μ.prod μ (observation ⁻¹' E) = ∫⁻ u, κ u (Prod.mk u ⁻¹' E) ∂ν

omit [IsProbabilityMeasure μ] in
theorem law_measurable (h : ViewLaw μ ν κ) : Measurable κ := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact h.sections (Prod.snd ⁻¹' s) (measurable_snd hs)

theorem law_diffuse [NullSingletonClass μ]
    (h : ViewLaw μ ν κ) (hn : NoReconstruction μ) :
    ∀ᵐ u ∂ν, NullSingletonClass (κ u) := by
  have hm := law_measurable h
  have hz (θ : ENNReal) (ht : θ ≠ 0) :
      ∀ᵐ u ∂ν, κ u (Prod.mk u ⁻¹' heavyAtoms κ θ) = 0 := by
    have he := no_heavy_atoms hn hm h.finite ht
    have hE := atoms_measurable hm h.finite θ
    rw [h.disintegrate _ hE] at he
    exact (lintegral_eq_zero_iff (h.sections _ hE)).mp he
  have ha : ∀ᵐ u ∂ν, ∀ n : ℕ, κ u (Prod.mk u ⁻¹' heavyAtoms κ (n:ENNReal)⁻¹) = 0 :=
    ae_all_iff.mpr fun n => hz _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  filter_upwards [ha] with u hu
  refine ⟨fun q => ?_⟩
  by_contra hq
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hq
  exact hq (measure_mono_null (Set.singleton_subset_iff.mpr hn.le) (hu n))

end BandGap

end Directions
