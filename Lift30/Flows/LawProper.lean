/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawSupport
public import Lift30.Flows.LawShift
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak spatial laws beyond compact mark spaces
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace Function
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T S : Ω → Ω} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {f : Ω → X} {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K]


omit [CompactSpace K] [MeasurableSpace Ω] in
theorem orbit_map (T : Ω → Ω) (f : Ω → X) {p : X → K} (hp : Measurable p)
    (x : Ω) (n : ℕ) :
    (orbitLaw T f x n).map p = orbitLaw T (p ∘ f) x n := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro b
  rw [ProbabilityMeasure.toMeasure_map,integral_map_of_stronglyMeasurable hp
      b.continuous.stronglyMeasurable,integral_orbitLaw,integral_orbitLaw]
  rfl

omit [CompactSpace K] in
theorem embedding_limit {e : X → K} (he : IsEmbedding e)
    {ν : ℕ → ProbabilityMeasure X} {ρ : ProbabilityMeasure X}
    (h : Tendsto (fun i => (ν i).map e) atTop (𝓝 (ρ.map e))) :
    Tendsto ν atTop (𝓝 ρ) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun U hU => ?_
  obtain ⟨G,hG,rfl⟩ := he.isInducing.isOpen_iff.mp hU
  simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_apply he.continuous.measurable
    hG.measurableSet] using ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG

structure TwoWay (U : Axis Ω) (f : Ω → X) (x : Ω) (η : ProbabilityMeasure X) : Prop where
  pos : Tendsto (orbitLaw U.pos f x) atTop (𝓝 η)
  neg : Tendsto (orbitLaw U.neg f x) atTop (𝓝 η)

structure SpatialLaw (μ : Measure Ω) (U : Axis Ω) (f : Ω → X) (η : Ω → ProbabilityMeasure X) :
    Prop where
  measurable : Measurable η
  fixed : ∀ j x, η (U.move j x) = η x
  convergence : ∀ᵐ x ∂μ, TwoWay U f x (η x)
  root : ∀ᵐ x ∂μ, f x ∈ (η x : Measure X).support
  ae : ∀ {A : Set X}, MeasurableSet A → (∀ᵐ x ∂μ, f x ∈ A) →
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(η x : Measure X), y ∈ A

variable [Nonempty X] {e : X → K} {d : K → X}

omit [CompactSpace K] [MetricSpace X] [BorelSpace X] [MetricSpace K] [BorelSpace K]
  [Nonempty X] in
theorem law_back (he : Measurable e) (hd : Measurable d) (hl : LeftInverse d e)
    {ρ : ProbabilityMeasure K} (hs : ∀ᵐ y ∂(ρ : Measure K), y ∈ Set.range e) :
    (ρ.map d).map e = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,Measure.map_map he hd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hs] with x hx
  obtain ⟨z,rfl⟩ := hx
  exact congrArg e (hl z)

end Directions.BandGap.Lift.Average
