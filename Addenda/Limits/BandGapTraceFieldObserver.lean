module

public import Addenda.Limits.BandGapTraceFieldApprox

/-!
# Uniform oscillation of the external gradient near each source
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


theorem field_compact_observer (hh : positiveTraceField h)
    (hb : ∀ p ∈ E, ‖p‖ ≤ B) (hR : 0 < R) (hr : B < R)
    (hH : ∀ z ∈ Q (R+2), ‖h z‖ ≤ H) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ B + L ≤ R ∧ ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧
      (∀ z ∈ Q (R+2), 0 ≤ lap v z ∧ ‖traceField v z‖ ≤ H+1) ∧
      ∀ p ∈ E, ∀ z ∈ Metric.ball p L, ‖traceField v z - h p‖ < δ := by
  have hc := (entropy_Q_compact (R+2)).uniformContinuousOn_of_continuous hh.1.continuousOn
  obtain ⟨a,ha,hq⟩ := Metric.uniformContinuousOn_iff.mp hc _ (half_pos hδ)
  obtain ⟨v,hv,hd⟩ := hh.2 (R+2) (by positivity) _ (lt_min (half_pos hδ) one_pos)
  let L := min a (R-B)
  have hl : 0 < L := lt_min ha (sub_pos.mpr hr)
  have hs : B + L ≤ R := by linarith only [show L ≤ R-B from min_le_right ..]
  refine ⟨L,hl,hs,v,hv,fun z hz => ⟨(hd z hz).1,?_⟩,fun p hp z hz => ?_⟩
  · have hg := (lt_min_iff.mp (hd z hz).2).2
    exact (norm_le_norm_sub_add _ (h z)).trans
      ((add_le_add hg.le (hH z hz)).trans_eq (add_comm _ _))
  have he : Metric.ball p L ⊆ Q (R+2) :=
    fun _ hw => (lap_window_inclusion hb (by linarith only [hs] : B + L ≤ R+2) hp hw).1
  have hw := hq z (he hz) p (he (Metric.mem_ball_self hl))
    ((Metric.mem_ball.mp hz).trans_le (min_le_left ..))
  rw [dist_eq_norm] at hw
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h z) _).trans_lt ?_
  exact (add_lt_add (lt_min_iff.mp (hd z (he hz)).2).1 hw).trans_eq (add_halves δ)

end BandGap

end Directions
