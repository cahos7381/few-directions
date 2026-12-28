module

public import Directions.Rigidity.BandGapChartBound

/-!
# From the circle control to full-scale angular tangents and near strips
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

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α B : ℝ}
variable {γ : Measure ℝ} {κ : ℂ × ℝ → Measure ℂ} {p : ℂ}
variable {φ : ℕ → ℕ} {F : ℕ → PlaneMap}


/-- All angular and fiber facts used by the narrow-strip argument, in one chart. -/
structure SlopeControl (μ : Measure ℂ) (γ : Measure ℝ) (κ : ℂ × ℝ → Measure ℂ) : Prop where
  finite : IsFiniteMeasure γ
  diffuse : NullSingletonClass γ
  mass : 1 ≤ γ.real Set.univ ∧ γ.real Set.univ ≤ 3/2
  support : ∀ p ∈ live μ, μ.map (slope p) ≤ γ
  dominated : pairSlopes μ ≤ γ
  ac : γ ≪ pairSlopes μ
  law : SlopeLaw μ γ κ
  sub : ∀ u, κ u Set.univ ≤ 1
  nonzero : ∀ᵐ v ∂γ, slopeMass μ κ v ≠ 0
  normal : ∀ᵐ u ∂μ.prod γ, ObserverNormal μ γ u.2 u.1 (κ u)
  horizontal : ∀ᵐ u ∂μ.prod γ, XDiffuse (κ u)
  line : ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, OnSlope u.1 u.2 q
  flat : ∀ᵐ v ∂γ, FlatAngle γ v
  near : ∀ᵐ u ∂μ.prod γ, κ u ≠ 0 → NearNegligible μ γ u.2 u.1

theorem chart_control [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : AngularControl Q μ Λ) (hd : XDiffuse μ) (hn : NoReconstruction μ)
    (hb : ∀ᵐ q ∂μ, ‖q‖ ≤ B) :
    ∃ κ, SlopeControl μ (activeSlopes μ Λ) κ := by
  have hf := chart_finite h
  have ha := chart_diffuse h
  obtain ⟨κ,hl,hs⟩ := slope_law_exists hd (bounded_real_lower hb) (chart_visible_ae h)
  have hac := chart_ac h
  refine ⟨κ,hf,ha,chart_mass h,fun _ hp => chart_visible h hp,chart_dominated h,hac,
    hl,hs,slope_mass_ne hl hac,?_,slope_target_diffuse hd hn hl,slope_on_line hd hl,
    slope_flat hd hn hl hac,slope_near_product hd hn hl hac⟩
  exact observer_normal_product (slope_law_measurable hl) (slope_tube_law hl)

theorem chart_zero_line [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : SlopeControl μ γ κ) (hd : XDiffuse μ) (hn : NoReconstruction μ)
    (hac : γ ≪ volume) : ∀ᵐ p ∂μ, ZeroLineDensity μ p := by
  have := h.finite
  have := h.diffuse
  exact slope_zero_line hd hn h.law h.ac hac

end BandGap

end Directions
