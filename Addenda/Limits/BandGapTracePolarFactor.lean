module

public import Addenda.Limits.BandGapTracePolarHorizontal

/-!
# Local factorization of analytic germs independent of the principal value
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

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


/-- Derivative in the source coordinate. -/
def traceHorizontal (F : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fun q => fderiv ℂ F q (1,0)

theorem trace_horizontal_analytic (hf : AnalyticAt ℂ F q) :
    AnalyticAt ℂ (traceHorizontal F) q := by
  exact ((hf.fderiv.contDiffAt (n := ω)).clm_apply contDiffAt_const).analyticAt

theorem trace_horizontal_deriv (hf : AnalyticAt ℂ F (p,w)) :
    deriv (fun z => F (z,w)) p = traceHorizontal F (p,w) := by
  have hu : HasDerivAt (fun z : ℂ => (z,w)) (1,0) p := by
    simpa using ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (𝕜 := ℂ) w p)).hasDerivAt
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p hu).deriv

theorem trace_factor_horizontal (hf : AnalyticAt ℂ F q)
    (hv : ∀ᶠ u in 𝓝 q, traceVertical F u = 0) :
    ∀ᶠ u in 𝓝 q, F u = F (u.1,q.2) := by
  obtain ⟨r,hr,ha⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hf.eventually_analyticAt.and hv)
  filter_upwards [Metric.ball_mem_nhds q hr] with u hu
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hu
  have h (w : ℂ) (hw : w ∈ Metric.ball q.2 r) : AnalyticAt ℂ F (u.1,w) ∧
      traceVertical F (u.1,w) = 0 := by
    apply ha
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hu.1,hw⟩
  have hg : AnalyticOnNhd ℂ (fun w => F (u.1,w)) (Metric.ball q.2 r) := by
    intro w hw
    exact (h w hw).1.comp (f := fun w => (u.1,w)) (x := w)
      (analyticAt_const.prod analyticAt_id)
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    hg.differentiableOn (fun w hw => (trace_vertical_deriv (h w hw).1).trans (h w hw).2)
    (Metric.mem_ball.mpr hu.2) (Metric.mem_ball_self hr)

theorem trace_both_flat (hf : AnalyticAt ℂ F q)
    (hv : ∀ᶠ u in 𝓝 q, traceVertical F u = 0)
    (hh : ∀ᶠ u in 𝓝 q, traceHorizontal F u = 0) :
    ∀ᶠ u in 𝓝 q, F u = F q := by
  have hu : ∀ᶠ z in 𝓝 q.1, AnalyticAt ℂ F (z,q.2) ∧ traceHorizontal F (z,q.2) = 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (hf.eventually_analyticAt.and hh)
  obtain ⟨r,hr,ha⟩ := Metric.nhds_basis_ball.eventually_iff.mp hu
  have hg : AnalyticOnNhd ℂ (fun z => F (z,q.2)) (Metric.ball q.1 r) := by
    intro z hz
    exact (ha hz).1.comp (f := fun z => (z,q.2)) (x := z) (analyticAt_id.prod analyticAt_const)
  filter_upwards [trace_factor_horizontal hf hv,
    continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds q.1 hr)] with u he hu
  exact he.trans (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    hg.differentiableOn (fun z hz => (trace_horizontal_deriv (ha hz).1).trans (ha hz).2)
    hu (Metric.mem_ball_self hr))

end BandGap

end Directions
