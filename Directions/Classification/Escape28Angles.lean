module

public import Directions.Classification.Escape28Atom
public import Directions.Margin.OpenAngle28Chart
public import Directions.Rigidity.BandGapLengthDiffuse

/-!
# Regularity of the limit and its full slope fibres without any discrete power law
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors OpenAngle28 Trace Trace.SampleScreen

variable {μ Λ : Measure ℂ} {P : ℕ → Finset ℂ} {B c : ℝ}

/-- A joint measure on the chart, with the second endpoint conditioned on the
first endpoint and slope. The upper cap here is the actual direction mass. -/
structure Sectors (μ Λ : Measure ℂ) (κ : ℂ × ℝ → Measure ℂ) : Prop where
  finite : IsFiniteMeasure (activeSlopes μ Λ)
  mass : 1 ≤ (activeSlopes μ Λ).real Set.univ ∧
    (activeSlopes μ Λ).real Set.univ ≤ Λ.real Set.univ
  support : ∀ p ∈ live μ, μ.map (slope p) ≤ activeSlopes μ Λ
  dominated : pairSlopes μ ≤ activeSlopes μ Λ
  ac : activeSlopes μ Λ ≪ pairSlopes μ
  law : SlopeLaw μ (activeSlopes μ Λ) κ
  sub : ∀ u, κ u Set.univ ≤ 1
  horizontal : ∀ᵐ u ∂μ.prod (activeSlopes μ Λ), XDiffuse (κ u)
  line : ∀ᵐ u ∂μ.prod (activeSlopes μ Λ), ∀ᵐ q ∂κ u, OnSlope u.1 u.2 q
  flat : ∀ᵐ v ∂activeSlopes μ Λ, FlatAngle (activeSlopes μ Λ) v
  near : ∀ᵐ u ∂μ.prod (activeSlopes μ Λ), κ u ≠ 0 →
    NearNegligible μ (activeSlopes μ Λ) u.2 u.1
  absolute : AngularAbsolute μ Λ
  length : LengthDiffuse μ
  observe : ∀ o, ObservationBound (centered μ o) (activeSlopes μ Λ)

theorem sector_existence [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsFiniteMeasure Λ]
    (hu : ∀ᵐ d ∂Λ, ‖d‖=1) (hv : ∀ p ∈ live μ, visible μ p ≤ Λ)
    (hb : ∀ᵐ p ∂μ, ‖p‖ ≤ B) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ) : ∃ κ, Sectors μ Λ κ := by
  have := isFiniteMeasure_of_le Λ (active_le (μ:=μ))
  let γ := activeSlopes μ Λ
  have hγ : IsFiniteMeasure γ := by unfold γ activeSlopes; infer_instance
  have hd : NullSingletonClass γ := diffuse_chart hu hl
  have hmass : 1 ≤ γ.real Set.univ ∧ γ.real Set.univ ≤ Λ.real Set.univ := by
    unfold γ activeSlopes
    rw [Measure.real,Measure.map_apply chart_measurable MeasurableSet.univ, Set.preimage_univ]
    exact active_mass hv
  have h₁ (p) (hp : p ∈ live μ) : μ.map (slope p) ≤ γ := by
    rw [← visible_chart]
    exact Measure.map_mono (active_visibility hv p hp) chart_measurable
  have h₂ : pairSlopes μ ≤ γ := by
    rw [← pair_chart]
    exact Measure.map_mono (active_pair hv) chart_measurable
  have h₃ : γ ≪ pairSlopes μ := by
    rw [← pair_chart]
    exact (active_ac μ Λ).map chart_measurable
  have hd' := x_diffuse_of_ray_null hl
  obtain ⟨κ,hκ,hsub⟩ := slope_law_exists hd' (bounded_real_lower hb)
    ((live_ae μ).mono h₁)
  have ha := ac_slopes hd' hn hb h₁ h₃ h₂
  have he : γ.map wrap = active μ Λ := by
    have := active_diffuse (Λ:=Λ) hl
    rw [show γ = (active μ Λ).map chart from rfl,Measure.map_map wrap_measurable chart_measurable]
    suffices wrap ∘ chart =ᵐ[active μ Λ] id by rw [Measure.map_congr this,Measure.map_id]
    filter_upwards [active_unit (μ:=μ) hu,(active μ Λ).ae_ne (-1)] with d hd hne
    exact wrap_chart hd hne
  have hc : active μ Λ ≪ arcLength := he ▸ (ha.map wrap_measurable).trans wrap_volume_absolute
  have hz := slope_zero_line hd' hn hκ h₃ ha
  have habs : AngularAbsolute μ Λ :=
    ⟨ha,hc,(Measure.absolutelyContinuous_of_le h₂).trans ha,
      (Measure.absolutelyContinuous_of_le (active_pair hv)).trans hc,
      fun p hp => (Measure.absolutelyContinuous_of_le (h₁ p hp)).trans ha,
      fun p hp => (Measure.absolutelyContinuous_of_le (active_visibility hv p hp)).trans hc,hz⟩
  exact ⟨κ,hγ,hmass,h₁,h₂,h₃,hκ,hsub,slope_target_diffuse hd' hn hκ,
    slope_on_line hd' hκ,slope_flat hd' hn hκ h₃,slope_near_product hd' hn hκ h₃,
    habs,length_diffuse_of_density hz,OpenAngle28.observed h₁⟩

end Directions.BandGap.Escape28
