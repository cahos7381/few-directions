module

public import Addenda.Limits.BandGapTraceCurveOrder

/-!
# Vertical fibres contained in a proper analytic level have locally isolated projections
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

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff


theorem vertical_fibre_isolated (hf : AnalyticAt ℂ F q)
    (hn : ¬ ∀ᶠ u in 𝓝 q, F u = 0) :
    ∀ᶠ x in 𝓝 q, (∀ᶠ w in 𝓝 x.2, F (x.1,w) = 0) → x.1 = q.1 := by
  obtain ⟨r,hr,ha⟩ := Metric.nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  have hw : ∃ y ∈ Metric.ball q r, F y ≠ 0 := by
    by_contra! h
    exact hn (Filter.mem_of_superset (Metric.ball_mem_nhds q hr) (fun _ hy => h _ hy))
  obtain ⟨y,hy,hm⟩ := hw
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hy
  have hp {z w : ℂ} (hz : z ∈ Metric.ball q.1 r) (hw : w ∈ Metric.ball q.2 r) :
      AnalyticAt ℂ F (z,w) := by
    apply ha
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hz,hw⟩
  let g := fun z => F (z,y.2)
  have hg : AnalyticOnNhd ℂ g (Metric.ball q.1 r) := by
    intro z hz
    exact (hp hz (Metric.mem_ball.mpr hy.2)).comp (f := fun z => (z,y.2)) (x := z)
      (analyticAt_id.prod analyticAt_const)
  have hc : ∀ᶠ z in 𝓝 q.1, z ≠ q.1 → g z ≠ 0 := by
    have hh := (hg q.1 (Metric.mem_ball_self hr)).eventually_eq_zero_or_eventually_ne_zero
    refine eventually_nhdsWithin_iff.mp (hh.resolve_left fun h => ?_)
    exact hm (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hr) h (Metric.mem_ball.mpr hy.1))
  filter_upwards [Metric.ball_mem_nhds q hr,continuousAt_fst.eventually hc] with x hx he hu
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hx
  have hv : AnalyticOnNhd ℂ (fun w => F (x.1,w)) (Metric.ball q.2 r) := by
    intro w hw
    exact (hp (Metric.mem_ball.mpr hx.1) hw).comp (f := fun w => (x.1,w)) (x := w)
      (analyticAt_const.prod analyticAt_id)
  by_contra h
  exact he h (hv.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (Metric.mem_ball.mpr hx.2) hu (Metric.mem_ball.mpr hy.2))

end BandGap

end Directions
