/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawTests

/-!
# Finite empirical laws and reconstruction from their moments
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace
variable {K I : Type*} [MeasurableSpace K]

def sample (s : Finset I) (hs : s.Nonempty) (x : I → K) : ProbabilityMeasure K :=
  ⟨(s.card : ENNReal)⁻¹ • ∑ i ∈ s, Measure.dirac (x i), by
    constructor
    have h : s.card ≠ 0 := hs.card_pos.ne'
    simp [ENNReal.inv_mul_cancel, h]⟩

theorem integral_sample [MeasurableSingletonClass K]
    (s : Finset I) (hs : s.Nonempty) (x : I → K) (g : K → ℝ) :
    (∫ y, g y ∂(sample s hs x : Measure K)) = (s.card : ℝ)⁻¹ * ∑ i ∈ s, g (x i) := by
  change (∫ y, g y ∂((s.card : ENNReal)⁻¹ • ∑ i ∈ s, Measure.dirac (x i))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (μ := fun i => Measure.dirac (x i))
    (f := g) (s := s) (fun _ _ => integrable_dirac (by simp))]
  simp

variable [MetricSpace K] [CompactSpace K] [BorelSpace K]

theorem measurable_from_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : X → ProbabilityMeasure K} (h : Continuous ν) :
    Measurable ν :=
  measurable_law fun g =>
    ((ProbabilityMeasure.continuous_integral_of_compactSpace g).comp h).measurable

variable [Nonempty K]

def fallback : ProbabilityMeasure K := ⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩

/-- On inputs outside the closed range of the tests a fixed point mass is used. -/
def decode (a : ℕ → ℝ) : ProbabilityMeasure K :=
  if ha : a ∈ Set.range (moments (K := K)) then
    moments_embedding.isEmbedding.toHomeomorph.symm ⟨a, ha⟩
  else fallback

theorem measurable_decode : Measurable (decode (K := K)) := by
  have he := moments_embedding (K := K)
  exact Measurable.dite (measurable_from_continuous he.isEmbedding.toHomeomorph.symm.continuous)
    (measurable_const (a := (⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩ :
      ProbabilityMeasure K))) he.isClosed_range.measurableSet

theorem decode_spec {a : ℕ → ℝ} (h : a ∈ Set.range (moments (K := K))) :
    moments (decode (K := K) a) = a := by
  rw [decode, dite_eq_left h]
  exact congrArg Subtype.val
    (moments_embedding.isEmbedding.toHomeomorph.apply_symm_apply ⟨a, h⟩)

theorem tendsto_decode {ι : Type*} {u : Filter ι} [u.NeBot] {ν : ι → ProbabilityMeasure K}
    {a : ℕ → ℝ} (h : ∀ j, Tendsto (fun n => moments (ν n) j) u (𝓝 (a j))) :
    Tendsto ν u (𝓝 (decode a)) := by
  have ht : Tendsto (moments ∘ ν) u (𝓝 a) := tendsto_pi_nhds.mpr h
  have ha := moments_embedding.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun i => ⟨ν i, rfl⟩)
  rwa [moments_embedding.isEmbedding.tendsto_nhds_iff, decode_spec ha]

end Directions.BandGap.Lift.Average
