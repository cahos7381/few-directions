module

public import Addenda.Limits.BandGapTraceFreeTail

/-!
# Uniform approximation gives continuity without compact support of the original measure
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


theorem soft_gradient_continuous_free (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hc : IsCompact E) (he : 0 < ε) : Continuous (softGradient μ ε E) := by
  choose K hk _ hq using fun n => soft_compact_approx μ hc he (tick_pos n)
  have h : TendstoUniformly (fun n => softGradient (μ.restrict (K n)) ε E)
      (softGradient μ ε E) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    filter_upwards [tick_tends.eventually (Ioc_mem_nhdsGT hδ)] with n hn z
    rw [dist_eq_norm]
    exact (hq n z).trans_le hn.2
  apply h.continuous
  exact (Eventually.of_forall fun n =>
    soft_gradient_continuous (hk n) (ae_restrict_mem (hk n).measurableSet) he E).frequently

theorem trace_continuous_free [IsFiniteMeasure μ] (hc : IsCompact E)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) : ContinuousOn f E := by
  have he : TendstoUniformlyOn (fun ε => softGradient μ ε E) f (𝓝[>] 0) E := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [trace_gradient_ball hl ht hδ,self_mem_nhdsWithin] with ε he hp p hm
    rw [dist_comm,dist_eq_norm]
    exact he p hm p (mem_closedBall_self (show 0 < ε from hp).le)
  apply he.continuousOn
  exact (eventually_mem_nhdsWithin.mono fun ε he =>
    (soft_gradient_continuous_free μ hc (show 0 < ε from he)).continuousOn).frequently

end BandGap

end Directions
