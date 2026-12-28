module

public import Directions.Rigidity.Mantle27DiscEquilibrium

/-!
# Uniform exterior comparison for an equilibrium probability on a small compact set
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

omit [IsFiniteMeasure ν] in
theorem Equilibrium.energy_upper [IsProbabilityMeasure ν]
    (h : Equilibrium K ν e) (hs : K ⊆ closedBall a r) :
    e ≤ log (2*r) := by
  obtain ⟨x,hx,he⟩ := (h.carried.and h.flat).exists
  rw [← he]
  have hu : ∀ᵐ y ∂ν, kernel x y ≤ log (2*r) := by
    filter_upwards [h.carried,(h.regular x).2] with y hy hn
    apply log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle x a y).trans (add_le_add (mem_closedBall.mp (hs hx))
      ((dist_comm _ _).trans_le (mem_closedBall.mp (hs hy))))
  simpa [potential] using integral_mono_ae (h.regular x).1 (integrable_const _) hu

omit [IsFiniteMeasure ν] in
theorem Equilibrium.exterior [IsProbabilityMeasure ν]
    (h : Equilibrium K ν e) (hr : 0 < r) (hs : K ⊆ closedBall a r)
    (hz : z ∈ sphere a (4*r)) :
    log (3*r) - log (2*r) ≤ green ν e z := by
  have hu : ∀ᵐ y ∂ν, log (3*r) ≤ kernel z y := by
    filter_upwards [h.carried] with y hy
    apply log_le_log (by positivity)
    rw [← dist_eq_norm]
    linarith only [mem_closedBall.mp (hs hy),mem_sphere.mp hz,dist_triangle z y a]
  have hl : log (3*r) ≤ potential ν z := by
    simpa [potential] using integral_mono_ae (integrable_const _) (h.regular z).1 hu
  exact sub_le_sub hl (h.energy_upper hs)

omit [IsFiniteMeasure ν] in
theorem Equilibrium.local_contacts [IsProbabilityMeasure ν]
    (h : Equilibrium K ν e) (hb : BoundedMass μ)
    (ha : ∀ z, RegularAt μ z) (hc : Continuous (potential μ))
    (hk : IsCompact K) (hr : 0 < r) (hs : K ⊆ closedBall a r)
    (hf : AnalyticOnNhd ℂ F (closedBall a (4*r)))
    (he : ∀ z ∈ K, potential μ z - (F z).re = c)
    (he' : ∀ᵐ z ∂μ.restrict K, potential ν z = e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ.restrict K,
      IsLocalMax (fun x => potential μ x - (F x).re - C * potential ν x) z := by
  have hu := obstacle_continuous (c := c) hc hf
  obtain ⟨M,hM⟩ := (isCompact_closedBall a (4*r)).exists_bound_of_continuousOn hu
  have hl : 0 < log (3*r) - log (2*r) :=
    sub_pos.mpr (log_lt_log (by positivity) (by linarith))
  let C := |M| / (log (3*r) - log (2*r))
  have hC : 0 ≤ C := div_nonneg (abs_nonneg _) hl.le
  have h₀ (z : ℂ) (hz : z ∈ sphere a (4*r)) : obstacle μ F c z ≤ C * green ν e z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.exterior hr hs hz) hC)
    unfold C
    rw [div_mul_cancel₀ _ hl.ne']
    have h₁ := hM _ (sphere_subset_closedBall hz)
    rw [Real.norm_eq_abs] at h₁
    exact (le_abs_self _).trans (h₁.trans (le_abs_self _))
  refine ⟨C,hC,?_⟩
  filter_upwards [ae_restrict_mem hk.measurableSet,he'] with z hz heq
  exact h.contact hb ha hc hk hf he hC h₀ hz
    (closedBall_subset_ball (show r < 4*r by linarith) (hs hz)) heq

end Disc

end Directions.Mantle
