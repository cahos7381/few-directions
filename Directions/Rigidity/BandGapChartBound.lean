module

public import Directions.Rigidity.BandGapChartActive

/-!
# Support observers and the pair distribution remain controlled in the slope chart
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


theorem visible_chart (μ : Measure ℂ) (p : ℂ) :
    (visible μ p).map chart = μ.map (slope p) := by
  have hm : Measurable (fun q => code (q-p)) :=
    code_measurable.comp (measurable_id.sub measurable_const)
  rw [visible,Measure.map_map chart_measurable hm]
  rfl

theorem pair_chart (μ : Measure ℂ) : (pairAngles μ).map chart = pairSlopes μ := by
  have hm : Measurable (fun e : ℂ × ℂ => code (e.2-e.1)) :=
    code_measurable.comp (measurable_snd.sub measurable_fst)
  rw [pairAngles,Measure.map_map chart_measurable hm]
  rfl

theorem chart_dominated (h : AngularControl Q μ Λ) :
    pairSlopes μ ≤ activeSlopes μ Λ := by
  rw [← pair_chart]
  exact Measure.map_mono h.dominated chart_measurable

theorem chart_ac (h : AngularControl Q μ Λ) :
    activeSlopes μ Λ ≪ pairSlopes μ := by
  rw [← pair_chart]
  exact h.ac.map chart_measurable

theorem chart_visible (h : AngularControl Q μ Λ) (hp : p ∈ live μ) :
    μ.map (slope p) ≤ activeSlopes μ Λ := by
  rw [← visible_chart]
  exact Measure.map_mono (h.all p hp) chart_measurable

theorem chart_visible_ae (h : AngularControl Q μ Λ) :
    ∀ᵐ p ∂μ, μ.map (slope p) ≤ activeSlopes μ Λ :=
  (live_ae μ).mono fun _ hp => chart_visible h hp

theorem bounded_real_lower (hb : ∀ᵐ q ∂μ, ‖q‖ ≤ B) :
    ∀ᵐ q ∂μ, -B ≤ q.re := by
  filter_upwards [hb] with q hq
  exact (abs_le.mp ((Complex.abs_re_le_norm q).trans hq)).1

end BandGap

end Directions
