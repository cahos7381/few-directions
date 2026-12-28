module

public import Directions.Rigidity.Mantle27DiscBarrier

/-!
# The logarithmic obstacle with a locally analytic field
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

def obstacle (μ : Measure ℂ) (F : ℂ → ℂ) (c : ℝ) :=
  (potential μ - fun z => (F z).re) - (fun _ => c)

def green (ν : Measure ℂ) (e : ℝ) := potential ν - fun _ => e

omit [IsFiniteMeasure μ] in
theorem obstacle_continuous (hc : Continuous (potential μ)) (hf : AnalyticOnNhd ℂ F D) :
    ContinuousOn (obstacle μ F c) D :=
  (hc.continuousOn.sub (Complex.continuous_re.comp_continuousOn hf.continuousOn)).sub
    continuousOn_const

theorem BoundedMass.obstacle_mean (h : BoundedMass μ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ F (closedBall z r)) :
    CircleIntegrable (obstacle μ F c) z r ∧
      circleAverage (obstacle μ F c) z r =
        circleAverage (potential μ) z r - (F z).re - c := by
  have hi := h.circle_int hr z
  have hj : CircleIntegrable (fun w => (F w).re) z r :=
    ((Complex.continuous_re.comp_continuousOn hf.continuousOn).mono
      sphere_subset_closedBall).circleIntegrable hr.le
  have hc := circleIntegrable_const c z r
  exact ⟨(hi.sub hj).sub hc,by rw [obstacle,circleAverage_sub (hi.sub hj) hc,
    circleAverage_sub hi hj,re_mean hr hf,circleAverage_const]⟩

theorem BoundedMass.green_mean (h : BoundedMass ν) (hr : 0 < r) (z : ℂ) :
    CircleIntegrable (green ν e) z r ∧
      circleAverage (green ν e) z r = circleAverage (potential ν) z r - e := by
  have hi := h.circle_int hr z
  have hc := circleIntegrable_const e z r
  exact ⟨hi.sub hc,by rw [green,circleAverage_sub hi hc,circleAverage_const]⟩

theorem BoundedMass.sub_obstacle (h : BoundedMass μ) (ha : ∀ z ∈ D, RegularAt μ z)
    (hf : AnalyticOnNhd ℂ F D) (hn : BoundedMass ν) (hx : ∀ᵐ w ∂ν, w ∈ K) :
    SubmeanOn (obstacle μ F c - C • green ν e) (D \ K) := by
  intro z r hr hsub
  have hs := hsub.trans sdiff_subset
  obtain ⟨hi,h₁⟩ := h.obstacle_mean (c := c) hr (hf.mono hs)
  obtain ⟨hj,h₂⟩ := hn.green_mean (e := e) hr z
  have he := hn.off_K_mean hx hr (fun _ hw => (hsub (ball_subset_closedBall hw)).2)
  refine ⟨hi.sub hj.const_smul,?_⟩
  rw [circleAverage_sub hi hj.const_smul,circleAverage_smul,h₁,h₂,he]
  exact sub_le_sub_right (sub_le_sub_right
    (sub_le_sub_right (h.submean hr (ha _ (hs (mem_closedBall_self hr.le)))) _) _) _

theorem BoundedMass.comparison (h : BoundedMass μ)
    (ha : ∀ z, RegularAt μ z) (hc : Continuous (potential μ))
    (hf : AnalyticOnNhd ℂ F (closedBall a R))
    (hn : BoundedMass ν) (hx : ∀ᵐ w ∂ν, w ∈ K) (hk : IsClosed K)
    (he : ∀ z, 0 ≤ green ν e z) (hC : 0 ≤ C)
    (h₀ : ∀ z ∈ K, obstacle μ F c z ≤ 0)
    (hb : ∀ z ∈ sphere a R, obstacle μ F c z ≤ C * green ν e z) :
    ∀ z ∈ closedBall a R, obstacle μ F c z ≤ C * green ν e z := by
  have hu := obstacle_continuous (c := c) hc hf
  have h₁ : ∀ x ∈ closedBall a R \ K,
      ContinuousWithinAt (obstacle μ F c - C • green ν e) (closedBall a R) x := by
    intro x hx'
    exact (hu x hx'.1).sub (continuousWithinAt_const.mul
      (((hn.off_continuous hx hk hx'.2).continuousWithinAt).sub continuousWithinAt_const))
  have h₂ := h.sub_obstacle (c := c) (C := C) (e := e)
    (fun _ _ => ha _) (hf.mono ball_subset_closedBall) hn hx
  have h₃ : ∀ x ∈ closedBall a R ∩ K, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝[closedBall a R] x, (obstacle μ F c - C • green ν e) y < ε := by
    intro x hx' ε hε
    filter_upwards [(hu _ hx'.1).eventually (gt_mem_nhds ((h₀ _ hx'.2).trans_lt hε))]
      with y hy
    exact (sub_le_self _ (mul_nonneg hC (he y))).trans_lt hy
  have h₄ := perforated hk h₁ h₂ h₃ (fun x hx' => sub_nonpos.mpr (hb _ hx'))
  intro z hz
  by_cases h' : z ∈ K
  · exact (h₀ _ h').trans (mul_nonneg hC (he _))
  exact sub_nonpos.mp (h₄ z ⟨hz,h'⟩)

end Disc

end Directions.Mantle
