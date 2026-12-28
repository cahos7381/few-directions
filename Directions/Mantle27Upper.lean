module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# An integrated upper limit with one-sided domination
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Convergence of the positive part gives the upper-limit inequality even when
no pointwise lower bound for the sequence is available. -/
theorem integrated_upper {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {B H : X → ℝ} {f : ι → X → ℝ} {a : ι → ℝ} {A : ℝ}
    (hB : Integrable B μ) (hH : Integrable H μ)
    (ha : Tendsto a l (𝓝 A))
    (hf : ∀ᶠ n in l, Integrable (f n) μ ∧ (∀ᵐ x ∂μ, f n x ≤ B x) ∧ a n ≤ ∫ x, f n x ∂μ)
    (hlim : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, f n x ≤ H x + ε) :
    A ≤ ∫ x, H x ∂μ := by
  let g := fun n x => max (f n x-H x) 0
  have hb : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖g n x‖ ≤ ‖B x‖+‖H x‖ := by
    filter_upwards [hf] with n hn
    filter_upwards [hn.2.1] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g n x from le_max_right ..)]
    apply max_le
    · rw [Real.norm_eq_abs,Real.norm_eq_abs]
      linarith only [hx,le_abs_self (B x),neg_le_abs (H x)]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hm : ∀ᶠ n in l, AEStronglyMeasurable (g n) μ :=
    hf.mono fun _ hn =>
      (((hn.1.sub' hH).aemeasurable).max aemeasurable_const).aestronglyMeasurable
  have hi := hB.norm.fun_add hH.norm
  have hg : Tendsto (fun n => ∫ x, g n x ∂μ) l (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ hm hb hi ?_
    filter_upwards [hlim] with x hx
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hx (ε/2) (half_pos he)] with n hn
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g n x from le_max_right ..)]
    exact max_lt (by linarith) he
  rw [integral_zero] at hg
  have he := tendsto_const_nhds.add hg (a := ∫ x, H x ∂μ)
  rw [add_zero] at he
  apply le_of_tendsto_of_tendsto ha he
  filter_upwards [hf,hb,hm] with n hn hb' hm'
  have hg' := hi.mono' hm' hb'
  rw [← integral_add hH hg']
  apply hn.2.2.trans
  exact integral_mono hn.1 (hH.fun_add hg') fun x => by
    change f n x ≤ H x + max (f n x-H x) 0
    linarith only [le_max_left (f n x-H x) 0]

end Directions.Mantle
