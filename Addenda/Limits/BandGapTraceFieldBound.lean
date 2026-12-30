module

public import Addenda.Limits.BandGapTraceFieldObserver

/-!
# A uniform entropy bound for the sum of the trace and a subharmonic gradient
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


theorem field_log_bound [IsFiniteMeasure μ] (hc : IsCompact E)
    (hb : ∀ p ∈ E, ‖p‖ ≤ B) (hR : 0 < R) (hr : B < R) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hh : positiveTraceField h) (hH : ∀ z ∈ Q (R+2), ‖h z‖ ≤ H)
    (hd : ‖c‖ ≤ C) (hD : 0 < M+1+C+(H+1)) (hδ : 0 < δ) :
    2 * diskArea * (∫ p in E, dampedNeg (fun p => f p + h p) c δ p ∂μ) ≤
      halfBound R (M+1+C+(H+1)) := by
  obtain ⟨L,hL,hB,v,hv,hv',hw⟩ := field_compact_observer hh hb hR hr hH (half_pos hδ)
  obtain ⟨ε,he,he',K,hk,hs,hg,ha⟩ := field_compact_source hc hl ht hm hL (half_pos hδ)
  have hμ : ∀ᵐ y ∂μ.restrict K, y ∈ K := ae_restrict_mem hk.measurableSet
  let U := tracePotential (μ.restrict K) ε E c
  let V := fun z => U z + v z
  have hu : ContDiff ℝ 2 U := trace_potential_smooth hk hμ he E c
  have hu' : ContDiff ℝ 2 V := hu.add hv
  have heq (z : ℂ) : traceField V z =
      softGradient (μ.restrict K) ε E z - c + traceField v z := by
    exact (trace_field_add hu hv z).trans
      (congrArg (· + traceField v z) (trace_potential_gradient hk hμ he E c z))
  have hΔ (z : ℂ) (hz : z ∈ Q (R+2)) : lap U z ≤ lap V z := by
    rw [trace_lap_add hu hv]
    exact le_add_of_nonneg_right (hv' z hz).1
  have hs' (z : ℂ) (hz : z ∈ Q R) :
      lapCloud (μ.restrict K) (s ε E) z ≤ lap V z := by
    have hx : lap U = lapCloud (μ.restrict K) (s ε E) :=
      (trace_potential_lap hk hμ he E c).trans
        (soft_lap_function hk hμ (variable_continuous ε E) (soft_radius_pos he E))
    rw [← hx]
    exact hΔ z ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩
  have hy (p : ℂ) (hp : p ∈ E) (z : ℂ) (hz : z ∈ Metric.ball p ε) :
      ‖traceField V z - (f p + h p - c)‖ < δ := by
    rw [heq,show softGradient (μ.restrict K) ε E z - c + traceField v z - (f p + h p - c) =
      (softGradient (μ.restrict K) ε E z - f p) + (traceField v z - h p) by ring]
    exact (norm_add_le ..).trans_lt
      ((add_lt_add (ha p hp z hz) (hw p hp z (ball_subset_ball he'.le hz))).trans_eq (add_halves δ))
  have hi := field_log_weight he hδ hc.measurableSet hb
    (by linarith only [he',hB] : B + ε ≤ R) (hf.add hh.1.measurable) hu' hs' hy
  rw [Measure.restrict_restrict_of_subset hs] at hi
  have hq (z : ℂ) (hz : z ∈ Q (R+2)) : max |dx V z| |dy V z| ≤ M+1+C+(H+1) := by
    refine (trace_field_max V z).trans ?_
    rw [heq]
    exact (norm_add_le ..).trans
      (add_le_add ((norm_sub_le ..).trans (add_le_add (hg z) hd)) (hv' z hz).2)
  exact hi.trans (weak_entropy hu' hR hD
    (fun z hz => (max_le_iff.mp (hq z hz)).1) (fun z hz => (max_le_iff.mp (hq z hz)).2)
    (fun z hz => (trace_potential_positive hk hμ he E c z).trans (hΔ z hz)) hδ)

end BandGap

end Directions
