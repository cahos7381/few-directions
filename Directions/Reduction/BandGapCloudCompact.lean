module

public import Directions.Reduction.BandGapCloudSample

/-!
# Weakly convergent subsequences of empirical measures in a common compact set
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

variable {P : ℕ → Finset ℂ} {S : Finset ℂ} {K : Set ℂ} {B : ℝ}

/-- Weak compactness on one compact carrier also gives convergence against every
continuous test function on the ambient plane. -/
theorem empirical_subsequence (hp : ∀ i, (P i).Nonempty)
    (hk : IsCompact K) (hs : ∀ i, (↑(P i) : Set ℂ) ⊆ K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℂ), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      EmpiricalLimit (P ∘ φ) μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨z,hz⟩ := hp 0
  let a : ℂ → K := fun p => if h : p ∈ K then ⟨p,h⟩ else ⟨z,hs 0 hz⟩
  have ha (i) (p) (h : p ∈ P i) : (a p).val = p := by
    dsimp [a]
    rw [dite_eq_left (hs i h)]
  let ν := fun i => cloudSample a (hp i)
  obtain ⟨ρ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq ν
  let μ : Measure ℂ := Measure.map (Subtype.val : K → ℂ) (ρ : Measure K)
  refine ⟨φ, μ, hφ, ⟨?_⟩, ?_⟩
  · rw [show μ = Measure.map (Subtype.val : K → ℂ) (ρ : Measure K) from rfl,
      Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  intro f hf
  have hi := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
    (hf.comp continuous_subtypeVal) hlim
  rw [show μ = Measure.map (Subtype.val : K → ℂ) (ρ : Measure K) from rfl,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]
  refine hi.congr' (Eventually.of_forall fun i => ?_)
  exact cloud_restrict a (hp (φ i)) f (ha (φ i))

end BandGap

end Directions
