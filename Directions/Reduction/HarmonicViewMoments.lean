module

public import Directions.Reduction.HarmonicViewDerivative

/-!
# An inequality of logarithmic profiles determines every positive moment
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}

variable {f g : ℂ → ℂ} [IsFiniteMeasure μ]

theorem Bounded.resolvent_origin (hf : Bounded μ f) (n : ℕ) :
    Tendsto (resolvent μ f n) (𝓝[≠] 0) (𝓝 (resolvent μ f n 0)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  unfold resolvent
  apply tendsto_integral_filter_of_dominated_convergence
    (F:=fun z x => f x ^ n / (1+z*f x)) (fun _ => 1 / (1-(1/2:ℝ)))
    (.of_forall fun z => (hf.rational z n).aestronglyMeasurable) _
    (integrable_const _)
  · exact Eventually.of_forall fun x => by
      apply ContinuousAt.tendsto
      fun_prop (disch := simp)
  · filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with z hz
    exact hf.bound.mono fun x hx => rational_bound (by simpa using hz)
      (by norm_num : (1/2:ℝ)<1) hx n

omit [IsFiniteMeasure μ] in
theorem resolvent_zero (μ : Measure ℂ) (f : ℂ → ℂ) (n : ℕ) :
    resolvent μ f n 0 = ∫ x, f x ^ n ∂μ := by simp [resolvent]

theorem Bounded.recursion (hf : Bounded μ f) (n : ℕ) (hw : ‖w‖<1) :
    resolvent μ f n w + w * resolvent μ f (n+1) w = resolvent μ f n 0 := by
  rw [resolvent_zero,resolvent,resolvent,←integral_const_mul,
    ←integral_add (hf.rational_int hw n) ((hf.rational_int hw (n+1)).const_mul w)]
  apply integral_congr_ae
  filter_upwards [hf.bound] with x hx
  have hd := denominator hw hx
  field_simp
  ring

variable [IsFiniteMeasure ν]

theorem Bounded.resolvent_succ (hf : Bounded μ f) (hg : Bounded ν g)
    (h : ∀ w : ℂ, ‖w‖<1 → resolvent μ f n w = resolvent ν g n w) :
    ∀ w : ℂ, ‖w‖<1 → resolvent μ f (n+1) w = resolvent ν g (n+1) w := by
  have e₀ := h 0 (by simp)
  have e (z : ℂ) (hz : ‖z‖<1) (hn : z≠0) :
      resolvent μ f (n+1) z = resolvent ν g (n+1) z := by
    have hy := hf.recursion n hz
    rw [e₀,h _ hz] at hy
    exact mul_left_cancel₀ hn (add_left_cancel (hy.trans (hg.recursion n hz).symm))
  intro w hw
  by_cases hn : w=0
  · subst w
    apply tendsto_nhds_unique_of_eventuallyEq (hf.resolvent_origin _) (hg.resolvent_origin _)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with z hz hu
    exact e z (by simpa using hu) hz
  exact e w hw hn

theorem Bounded.moments (hf : Bounded μ f) (hg : Bounded ν g)
    (hm : ∀ w : ℂ, ‖w‖<1 → (profile ν g w).re ≤ (profile μ f w).re) (hn : 0<n) :
    (∫ x, f x ^ n ∂μ) = ∫ y, g y ^ n ∂ν := by
  have h (k : ℕ) (hk : 0<k) : ∀ w : ℂ, ‖w‖<1 → resolvent μ f k w = resolvent ν g k w := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ hw => hf.resolvent_one hg hm hw
    | succ k _ ih => exact hf.resolvent_succ hg ih
  simpa only [resolvent_zero] using h n hn 0 (by simp)

end HarmonicView

end Directions
