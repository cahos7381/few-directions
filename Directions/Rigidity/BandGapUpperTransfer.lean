module

public import Directions.Rigidity.BandGapUpperLength

/-!
# Upper-density criteria for length support and Cauchy limits on any diffuse observer law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


variable {S T : Set ℂ} {n : ℕ}


theorem density_zero_ae (h : LengthDiffuse μ) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    ∀ᵐ z ∂μ, ZeroLineDensity ν z := by
  have he : ∀ᵐ z ∂μ, ∀ n : ℕ, z ∉ heavySites ν n := by
    apply ae_all_iff.mpr
    intro n
    simp only [ae_iff,not_not]
    exact h _ (heavy_finite ν n)
  exact he.mono fun _ hz => zero_of_light hz

theorem carried_of_positive_density (μ : Measure ℂ) [IsFiniteMeasure μ]
    (h : ∀ᵐ z ∂μ, ¬ZeroLineDensity μ z) : LengthCarried μ := by
  refine ⟨fun n : ℕ => heavySites μ n,heavy_finite μ,?_⟩
  rw [ae_iff] at h
  apply measure_mono_null _ h
  intro z hz
  exact not_not.mpr (zero_of_light (fun n hn => hz (Set.mem_iUnion.mpr ⟨n,hn⟩)))

theorem vanishing_principal_value (h : LengthDiffuse μ) (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hr : ∀ x : ℂ, LogRegular ν x) :
    ∀ᵐ z ∂μ, (∀ x : ℂ, planeLog ν z ≤ planeLog ν x) →
      Tendsto (truncatedCauchy ν z) (𝓝[>] 0) (𝓝 0) := by
  exact (density_zero_ae h ν).mono fun _ hz => cauchy_tends_zero hz hr

end BandGap

end Directions
