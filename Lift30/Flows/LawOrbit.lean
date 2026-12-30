/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawSample

/-!
# A shift-invariant empirical law on a compact metric mark space
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {Ω : Type*} {T S : Ω → Ω} {f : Ω → K}

def orbitLaw (T : Ω → Ω) (f : Ω → K) (ω : Ω) (n : ℕ) : ProbabilityMeasure K :=
  sample (range (n + 1)) (by simp) (fun i => f (T^[i] ω))

omit [CompactSpace K] in
theorem integral_orbitLaw (T : Ω → Ω) (f : Ω → K) (ω : Ω) (n : ℕ) (g : K → ℝ) :
    (∫ y, g y ∂(orbitLaw T f ω n : Measure K)) =
      birkhoffAverage ℝ T (g ∘ f) (n + 1) ω := by
  rw [orbitLaw, integral_sample, card_range]
  rfl

variable [Nonempty K]

def law (T : Ω → Ω) (f : Ω → K) (ω : Ω) : ProbabilityMeasure K :=
  decode (fun j => upper T (denseSeq C(K, ℝ) j ∘ f) ω)

theorem law_invariant (T : Ω → Ω) (f : Ω → K) (ω : Ω) :
    law T f (T ω) = law T f ω := by
  unfold law
  congr 1
  funext j
  exact upper_invariant (fun x => test_bound (denseSeq C(K, ℝ) j) (f x)) T ω

theorem law_of_moments (T S : Ω → Ω) (f : Ω → K) {ω : Ω}
    (ht : ∀ j, Tendsto (fun n => birkhoffAverage ℝ S (denseSeq C(K, ℝ) j ∘ f) n ω)
      atTop (𝓝 (upper T (denseSeq C(K, ℝ) j ∘ f) ω))) :
    Tendsto (orbitLaw S f ω) atTop (𝓝 (law T f ω)) := by
  apply tendsto_decode
  intro j
  simp only [moments, integral_orbitLaw]
  exact (tendsto_add_atTop_iff_nat 1).mpr (ht j)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem measurable_law_map (hT : Measurable T) (hf : Measurable f) :
    Measurable (law T f) :=
  measurable_decode.comp (Measurable.of_eval (fun j =>
    measurable_upper hT ((denseSeq C(K, ℝ) j).continuous.measurable.comp hf)))

theorem orbitLaw_limit (hT : MeasurePreserving T μ μ) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (orbitLaw T f ω) atTop (𝓝 (law T f ω)) := by
  have h (j : ℕ) := pointwise hT ((denseSeq C(K, ℝ) j).continuous.measurable.comp hf)
    (fun ω => test_bound (denseSeq C(K, ℝ) j) (f ω))
  exact (ae_all_iff.mpr h).mono fun _ hh => law_of_moments T T f hh

theorem orbitLaw_reverse_limit (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (orbitLaw S f ω) atTop (𝓝 (law T f ω)) := by
  have h (j : ℕ) := reverse hT hS hST hTS ((denseSeq C(K, ℝ) j).continuous.measurable.comp hf)
    (fun ω => test_bound (denseSeq C(K, ℝ) j) (f ω))
  exact (ae_all_iff.mpr h).mono fun _ hh => law_of_moments T S f hh

theorem empirical (hT : MeasurePreserving T μ μ) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, ∀ g : C(K, ℝ), Tendsto (fun n => birkhoffAverage ℝ T (g ∘ f) n ω)
      atTop (𝓝 (∫ x, g x ∂(law T f ω : Measure K))) := by
  filter_upwards [orbitLaw_limit hT hf] with ω hω
  intro g
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [integral_orbitLaw] using
    ProbabilityMeasure.tendsto_integral_of_compactSpace g hω

theorem empirical_reverse (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, ∀ g : C(K, ℝ), Tendsto (fun n => birkhoffAverage ℝ S (g ∘ f) n ω)
      atTop (𝓝 (∫ x, g x ∂(law T f ω : Measure K))) := by
  filter_upwards [orbitLaw_reverse_limit hT hS hST hTS hf] with ω hω
  intro g
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [integral_orbitLaw] using
    ProbabilityMeasure.tendsto_integral_of_compactSpace g hω

end Directions.BandGap.Lift.Average
