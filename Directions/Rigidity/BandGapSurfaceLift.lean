module

public import Directions.Rigidity.BandGapSurfaceProject

/-!
# Analytic neighborhoods and logarithmic potentials pull back along nonreal projections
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


theorem live_unproject (hv : v.im ≠ 0) (hz : z ∈ live (ρ.map (Plex.project v))) :
    HarmonicView.undo v z ∈ live ρ := by
  intro r hr
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp (HarmonicView.undo_continuous v) z r hr
  have hm : Measurable (Plex.project v) := by unfold Plex.project; fun_prop
  have hu := hz δ hδ
  rw [Measure.map_apply hm measurableSet_ball] at hu
  apply hu.trans_le
  apply measure_mono
  intro x hx
  have he : HarmonicView.undo v (Plex.project v x) = x :=
    Plex.injective hv (HarmonicView.undo_view hv _)
  have hh := hd _ (mem_ball.mp hx)
  rw [he] at hh
  exact mem_ball.mpr hh

theorem projected_analytic (hv : v.im ≠ 0)
    (hf : ∀ x ∈ live ρ, AnalyticAt ℂ F (Plex.project v x)) :
    ∀ z ∈ live (ρ.map (Plex.project v)), AnalyticAt ℂ F z := by
  intro z hz
  have h := hf _ (live_unproject hv hz)
  rwa [HarmonicView.undo_view hv] at h

theorem projected_log (ρ : Measure ℂ) (v x : ℂ) :
    planeLog (ρ.map (Plex.project v)) (Plex.project v x) = Frost.U ρ v x := by
  have hm : Measurable (Plex.project v) := by unfold Plex.project; fun_prop
  have he : Measurable (fun y : ℂ => Real.log ‖Plex.project v x - y‖) := by fun_prop
  exact integral_map hm.aemeasurable he.aestronglyMeasurable

end BandGap

end Directions
