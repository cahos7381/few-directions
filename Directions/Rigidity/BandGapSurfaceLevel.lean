module

public import Directions.Rigidity.BandGapSurfaceLift
public import Directions.Rigidity.MastSpectrum

/-!
# The sample-independent planar principle supplies the entire level principle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ρ : Measure ℂ} {C α B D r : ℝ} {v x y z : ℂ} {F : ℂ → ℂ}


theorem surface_clear_of_plane [IsFiniteMeasure μ] (h : PlanePrinciple)
    (ha : 0 < α) (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B)
    (hp : ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ.real (Metric.ball z r) ≤ C * (2*r)^α)
    (hz : ∀ᵐ z ∂μ, ZeroLineDensity μ z) : Orchard.SurfaceClear μ := by
  intro ρ hρ v hv F hf c
  have hm : Measurable (Plex.project v) := by unfold Plex.project; fun_prop
  have hd := projected_data ha hb hp hz hρ hv
  have he := h _ hd F (projected_analytic hv hf) c
  filter_upwards [ae_of_ae_map hm.aemeasurable he] with x hx
  rw [projected_log] at hx
  exact hx

theorem level_of_plane (hp : PlanePrinciple) : Mast.LevelPrinciple := by
  intro μ _ C α B _ ha _ hb h hz
  exact surface_clear_of_plane hp ha hb h hz

end BandGap

end Directions
