module

public import Directions.Rigidity.Mantle27DiscWeighted

/-!
# The equilibrium condition and local upper contact at its regular boundary points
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

structure Equilibrium (K : Set ℂ) (ν : Measure ℂ) (e : ℝ) : Prop where
  carried : ∀ᵐ w ∂ν, w ∈ K
  regular : ∀ z, RegularAt ν z
  floor : ∀ z, e ≤ potential ν z
  flat : ∀ᵐ z ∂ν, potential ν z = e

omit [IsFiniteMeasure ν] in
theorem Equilibrium.bounded (h : Equilibrium K ν e) (hk : IsCompact K) : BoundedMass ν := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨B,h.carried.mono fun _ hw => hB _ hw⟩

omit [IsFiniteMeasure ν] in
theorem Equilibrium.nonneg (h : Equilibrium K ν e) (z : ℂ) : 0 ≤ green ν e z :=
  sub_nonneg.mpr (h.floor z)

theorem Equilibrium.contact (h : Equilibrium K ν e) (hb : BoundedMass μ)
    (ha : ∀ z, RegularAt μ z) (hc : Continuous (potential μ))
    (hk : IsCompact K) (hf : AnalyticOnNhd ℂ F (closedBall a R))
    (he : ∀ z ∈ K, potential μ z - (F z).re = c)
    (hC : 0 ≤ C) (hs : ∀ z ∈ sphere a R, obstacle μ F c z ≤ C * green ν e z)
    (hz : z ∈ K) (hz' : z ∈ ball a R) (hz'' : potential ν z = e) :
    IsLocalMax (fun x => potential μ x - (F x).re - C * potential ν x) z := by
  have h₀ (x : ℂ) (hx : x ∈ K) : obstacle μ F c x ≤ 0 := sub_nonpos.mpr (he x hx).le
  have hcomp := hb.comparison ha hc hf (h.bounded hk) h.carried hk.isClosed h.nonneg hC h₀ hs
  change ∀ᶠ x in 𝓝 z, potential μ x - (F x).re - C * potential ν x ≤
      potential μ z - (F z).re - C * potential ν z
  filter_upwards [isOpen_ball.mem_nhds hz'] with x hx
  have h₁ : potential μ x - (F x).re - c ≤ C * (potential ν x - e) :=
    hcomp x (ball_subset_closedBall hx)
  rw [he z hz,hz'']
  linarith only [h₁]

end Disc

end Directions.Mantle
