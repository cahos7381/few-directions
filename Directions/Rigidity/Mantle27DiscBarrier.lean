module

public import Directions.Rigidity.Mantle27DiscOutside

/-!
# Comparison across an arbitrary closed subset of a disk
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

def SubmeanOn (u : ℂ → ℝ) (D : Set ℂ) : Prop :=
  ∀ z : ℂ, ∀ r : ℝ, 0 < r → closedBall z r ⊆ D →
    CircleIntegrable u z r ∧ u z ≤ circleAverage u z r

theorem circle_int_eq (hi : CircleIntegrable u z r) (hr : 0 < r)
    (he : EqOn g u (sphere z r)) : CircleIntegrable g z r := by
  apply turn_integrable.mpr
  exact (turn_integrable.mp hi).congr (ae_of_all _ fun θ => (he (circleMap_mem_sphere z hr.le θ)).symm)

/-- Only an upper trace at the holes is required. -/
theorem perforated (hk : IsClosed K)
    (hc : ∀ x ∈ closedBall a R \ K, ContinuousWithinAt u (closedBall a R) x)
    (hs : SubmeanOn u (ball a R \ K))
    (hh : ∀ x ∈ closedBall a R ∩ K, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝[closedBall a R] x, u y < ε)
    (hb : ∀ x ∈ sphere a R, u x ≤ 0) : ∀ x ∈ closedBall a R \ K, u x ≤ 0 := by
  let v := Kᶜ.indicator u
  have he : EqOn v u Kᶜ := fun _ hx => indicator_of_mem hx _
  have huc : UpperSemicontinuousOn v (closedBall a R) := by
    intro x hx
    apply upperSemicontinuousWithinAt_iff.mpr
    intro ε hε
    by_cases h₁ : x ∈ K
    · rw [show v x = 0 from indicator_of_notMem (notMem_compl_iff.mpr h₁) _] at hε
      filter_upwards [hh _ ⟨hx,h₁⟩ ε hε] with y hy
      by_cases h₂ : y ∈ K
      · rwa [show v y = 0 from indicator_of_notMem (notMem_compl_iff.mpr h₂) _]
      rwa [he h₂]
    rw [he h₁] at hε
    filter_upwards [((hc _ ⟨hx,h₁⟩).eventually (gt_mem_nhds hε)),
      eventually_nhdsWithin_of_eventually_nhds (hk.isOpen_compl.eventually_mem h₁)] with y hy hy'
    rwa [he hy']
  have hu : ∀ x ∈ closedBall a R, v x ≤ 0 := by
    apply maximum (isCompact_closedBall _ _) huc
    intro x hx hp
    have h₁ : x ∉ K := by
      intro h
      rw [show v x = 0 from indicator_of_notMem (notMem_compl_iff.mpr h) _] at hp
      exact lt_irrefl _ hp
    have h₂ : x ∈ ball a R := by
      rcases (mem_closedBall.mp hx).eq_or_lt with e|h
      · exact ((he h₁).trans_le (hb x (mem_sphere.mpr e))).not_gt hp |>.elim
      exact mem_ball.mpr h
    obtain ⟨r,hr,ht⟩ := nhds_basis_closedBall.mem_iff.mp
      ((isOpen_ball.sdiff hk).mem_nhds (show x ∈ ball a R \ K from ⟨h₂,h₁⟩))
    obtain ⟨hi,havg⟩ := hs x r hr ht
    have he' : EqOn v u (sphere x r) :=
      fun _ hw => he (ht (sphere_subset_closedBall hw)).2
    refine ⟨r,hr,fun _ hw => ball_subset_closedBall (ht (sphere_subset_closedBall hw)).1,
      circle_int_eq hi hr he',?_⟩
    rw [he h₁,circleAverage_congr_sphere (show EqOn v u (sphere x |r|) by
      rwa [abs_of_pos hr])]
    exact havg
  intro x hx
  rw [← he hx.2]
  exact hu _ hx.1

end Disc

end Directions.Mantle
