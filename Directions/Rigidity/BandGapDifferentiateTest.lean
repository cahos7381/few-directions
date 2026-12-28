module

public import Directions.Rigidity.BandGapDifferentiateRational

/-!
# The rational test is measurable and suffices for all real radii
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}


theorem limit_of_ratio_test (hf : ∀ r, Tendsto F (𝓝[>] r) (𝓝 (F r)))
    (hm : ∀ r, Tendsto M (𝓝[>] r) (𝓝 (M r))) (hp : ∀ r, 0 ≤ M r)
    (h : RatioTest F M) : Tendsto (fun r => F r/M r) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  obtain ⟨d,hd⟩ := h ⟨q,hq⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds
    (show 0 < ratVal d from d.property)).filter_mono nhdsWithin_le_nhds] with r hr hr'
  rw [Real.dist_eq,sub_zero]
  rcases (hp r).eq_or_lt with hz|hu
  · rwa [← hz,div_zero,abs_zero]
  rw [abs_div,abs_of_pos hu]
  exact lt_of_le_of_lt ((div_le_iff₀ hu).mpr
    (extend_ratio_test hr hr' (hf r) (hm r) hd)) hq'

theorem ratio_test_measurable {α : Type} [MeasurableSpace α]
    {A B : α → ℝ → ℝ} (ha : ∀ r, Measurable (fun u => A u r))
    (hb : ∀ r, Measurable (fun u => B u r)) :
    MeasurableSet {u | RatioTest (A u) (B u)} := by
  unfold RatioTest
  simp only [Set.ofPred_forall,Set.ofPred_exists]
  refine MeasurableSet.iInter fun e => MeasurableSet.iUnion fun d =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  simp only [← Real.norm_eq_abs]
  exact measurableSet_le (ha _).norm (measurable_const.mul (hb _))

end BandGap

end Directions
