module

public import Addenda.Limits.BandGapTraceLocalWindow

/-!
# Local holomorphic correction and a countable covering of the analytic locus
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}


theorem local_field_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticAt ℂ h a) (hs : MeasurableSet T) (hp : logPolar T) :
    ∃ ρ : ℝ, 0 < ρ ∧ μ (Metric.ball a ρ ∩ fieldSites μ h T) = 0 := by
  obtain ⟨ρ,hρ,ha⟩ := local_square_approx hh
  obtain ⟨g,hg,hq,he⟩ := square_field_trim ha
  let _ := trace_push_finite μ a ρ
  have hν := square_field_null (tracePush μ a ρ) hq hg hs hp
  have hm : MeasurableSet (Metric.ball 0 1 ∩ fieldSites (tracePush μ a ρ) g T) :=
    measurableSet_ball.inter (field_target_measurable (tracePush μ a ρ) hg hs)
  refine ⟨ρ,hρ,measure_mono_null ?_ (trace_push_preimage_null μ a hρ hm hν)⟩
  rintro p ⟨hp,hd,c,hc,ht⟩
  have hw : ‖traceZoom a ρ p‖ < 1 := by
    rw [traceZoom,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,
      div_lt_iff₀ hρ,one_mul,← dist_eq_norm]
    exact Metric.mem_ball.mp hp
  refine ⟨by rw [Metric.mem_ball,dist_zero_right]; exact hw,
    trace_push_density a hρ hd,c,?_,trace_push_value a hρ ht⟩
  rw [he _ (unit_in_square hw.le),trace_zoom_inv a p hρ]
  exact hc

theorem analytic_field_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) (hs : MeasurableSet T) (hp : logPolar T) :
    μ (S ∩ fieldSites μ h T) = 0 := by
  choose! r hr hv using fun z hz => local_field_null μ (hh z hz) hs hp
  have hn (z : ℂ) (hz : z ∈ S) : Metric.ball z (r z) ∈ 𝓝[S] z :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (hr z hz))
  obtain ⟨A,ha,hc,hq⟩ := TopologicalSpace.countable_cover_nhdsWithin hn
  have hw : μ (⋃ z ∈ A, Metric.ball z (r z) ∩ fieldSites μ h T) = 0 :=
    (measure_biUnion_null_iff hc).mpr fun z hz => hv z (ha hz)
  refine measure_mono_null ?_ hw
  rintro p ⟨hp,ht⟩
  obtain ⟨z,hz,he⟩ := Set.mem_iUnion₂.mp (hq hp)
  exact Set.mem_iUnion₂.mpr ⟨z,hz,he,ht⟩

theorem analytic_level_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) :
    μ {p ∈ S | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))} = 0 := by
  refine measure_mono_null ?_ (analytic_field_null μ hh.neg
    (measurableSet_singleton 0) (log_polar_singleton 0))
  rintro p ⟨hp,hd,ht⟩
  exact ⟨hp,hd,h p,add_neg_cancel _,ht⟩

theorem holomorphic_level_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hs : IsOpen S) (hh : DifferentiableOn ℂ h S) :
    μ {p ∈ S | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))} = 0 := by
  exact analytic_level_null μ (hh.analyticOnNhd hs)

end BandGap

end Directions
