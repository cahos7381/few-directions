module

public import Directions.Rigidity.BandGapChartControl

/-!
# Normal slope fibers and flat tangents in the sharp and general limit problems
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


theorem sharp_slope_control (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    ∃ κ, SlopeControl μ (activeSlopes μ Λ) κ := by
  have := h.probability
  have := h.diffuse
  exact chart_control ha (x_diffuse_of_ray_null h.line) h.graph h.cloud.compact

theorem affine_slope_control (h : AffineCloud Q φ F μ C α)
    (ha : AngularControl (moved Q φ F) μ Λ) :
    ∃ κ, SlopeControl μ (activeSlopes μ Λ) κ := by
  have := h.probability
  have := h.diffuse
  exact chart_control ha (x_diffuse_of_ray_null h.line) h.graph h.cloud.compact

theorem affine_slopes (hg : ∀ i, General (Q i))
    (hsize : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ),
      AffineCloud Q φ F μ C α ∧ AngularControl (moved Q φ F) μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ := by
  obtain ⟨φ,F,μ,Λ,C,α,h,ha⟩ := affine_angular hg hsize hc hm
  obtain ⟨κ,hκ⟩ := affine_slope_control h ha
  exact ⟨φ,F,μ,Λ,C,α,κ,h,ha,hκ⟩

theorem sharp_slope_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (W : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ), SharpCloud W μ C α ∧ AngularControl W μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ := by
  rw [sharp_angular_reduction]
  constructor
  · rintro h ⟨W,μ,Λ,C,α,κ,hw,ha,_⟩
    exact h ⟨W,μ,Λ,C,α,hw,ha⟩
  rintro h ⟨W,μ,Λ,C,α,hw,ha⟩
  obtain ⟨κ,hκ⟩ := sharp_slope_control hw ha
  exact h ⟨W,μ,Λ,C,α,κ,hw,ha,hκ⟩

end BandGap

end Directions
