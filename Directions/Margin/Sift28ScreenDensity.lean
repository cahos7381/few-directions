module

public import Directions.Margin.Sift28Screen
public import Directions.Margin.OpenAngle28Chart

/-!
# Vanishing linear density and an absolutely continuous submeasure of the same chart law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal
open Trace Slab Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α : ℝ}

/-- Both the projected upper bound and the active law use the same direction limit. -/
theorem retained_density [IsFiniteMeasure Λ] (h : Retained Q μ C α) (hl : DirectionLimit Q Λ)
    (hu : ∀ᵐ d ∂Λ, ‖d‖ = 1) :
    (∀ᵐ p ∂μ, ZeroLineDensity μ p) ∧ ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧
      γ ≪ volume ∧ γ ≤ chartLaw Λ ∧ ObservationBound (centered μ 0) γ := by
  have := h.probability
  have := h.diffuse
  have hn := retained_nonempty h
  have hv (p : ℂ) (hp : p ∈ live μ) : BandGap.visible μ p ≤ Λ :=
    OpenAngle28.visible_le (fun i => (h.regular i).gen) hn h.bounded h.limit hl
      (live_accumulates hn h.limit hp)
  have hf := isFiniteMeasure_of_le Λ (active_le (μ := μ))
  let γ := activeSlopes μ Λ
  have hγ : IsFiniteMeasure γ := by unfold γ activeSlopes; infer_instance
  have hd : NullSingletonClass γ := OpenAngle28.diffuse_chart hu h.line
  have h₁ (p) (hp : p ∈ live μ) : μ.map (slope p) ≤ γ := by
    rw [← visible_chart]
    exact Measure.map_mono (active_visibility hv p hp) chart_measurable
  have h₂ : pairSlopes μ ≤ γ := by
    rw [← pair_chart]
    exact Measure.map_mono (active_pair hv) chart_measurable
  have h₃ : γ ≪ pairSlopes μ := by
    rw [← pair_chart]
    exact (active_ac μ Λ).map chart_measurable
  have hx := x_diffuse_of_ray_null h.line
  have ha := OpenAngle28.ac_slopes hx h.graph h.cloud.compact h₁ h₃ h₂
  have hu' : γ ≤ chartLaw Λ := Measure.map_mono active_le chart_measurable
  obtain ⟨κ,hκ,_⟩ := slope_law_exists hx (bounded_real_lower h.cloud.compact) ((live_ae μ).mono h₁)
  exact ⟨slope_zero_line hx h.graph hκ h₃ ha,γ,hγ,ha,hu',OpenAngle28.observed h₁ 0⟩

end Directions.BandGap.Sift
