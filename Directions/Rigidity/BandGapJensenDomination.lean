module

public import Directions.Rigidity.BandGapJensenDerivative

/-!
# Pointwise comparison of logarithmic masses yields domination or absolute continuity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ξ ω η : Measure ℂ} {z w v : ℂ} {D t : ℝ≥0∞}
variable {r s R a u B C : ℝ} {S T : Set ℂ}


theorem excess_dominates [IsFiniteMeasure ω] [IsFiniteMeasure η] (hD : D ≠ ⊤)
    (h : ∀ᵐ z ∂ω, CompareExcessAt ω η z D) : ω ≤ D • η := by
  have he : (1 : ℂ → ℝ≥0∞) ≤ᵐ[ω] D • η.rnDeriv ω := by
    filter_upwards [live_ae ω,Besicovitch.ae_tendsto_rnDeriv η ω,h] with z hz hr hu
    exact excess_derivative hz hD hr hu
  have hh := withDensity_mono he
  rw [withDensity_one,withDensity_smul _ (Measure.measurable_rnDeriv _ _)] at hh
  intro S
  refine (hh S).trans ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.withDensity_rnDeriv_le η ω S) _

theorem excess_absolute [IsFiniteMeasure ω] [IsFiniteMeasure η]
    (h : ∀ᵐ z ∂ω, ∃ D, D ≠ ⊤ ∧ CompareExcessAt ω η z D) : ω ≪ η := by
  have he : ∀ᵐ z ∂ω, η.rnDeriv ω z ≠ 0 := by
    filter_upwards [live_ae ω,Besicovitch.ae_tendsto_rnDeriv η ω,h] with z hz hr hu
    obtain ⟨D,hD,hu⟩ := hu
    intro h₀
    have hh := excess_derivative hz hD hr hu
    rw [h₀,mul_zero] at hh
    exact zero_lt_one.not_ge hh
  exact (withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv _ _).aemeasurable he).trans
    (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le η ω))

theorem length_excess_zero [IsFiniteMeasure ω] [IsFiniteMeasure η]
    (hw : LengthDiffuse ω) (hc : LengthCarried η)
    (h : ∀ᵐ z ∂ω, ∃ D, D ≠ ⊤ ∧ CompareExcessAt ω η z D) : ω = 0 := by
  exact diffuse_ac_carried_zero hw hc (excess_absolute h)

end BandGap

end Directions
