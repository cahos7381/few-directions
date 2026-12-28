module

public import Directions.Rigidity.Mantle27TurnCoords

/-!
# From nonreal determinant bounds to a genuine real-centered mean
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Metric Real
open scoped ComplexConjugate

variable {G : ℂ → ℝ} {x t A : ℝ}

def score (a : ℝ) (f : ℂ → ℂ) (z : ℂ) := a * Real.log ‖f z‖

/-- All bounds and convergence assumptions on the circle are only for nonreal
parameters. There is no lower bound on the finite determinants. -/
structure Pencil (G : ℂ → ℝ) (x t : ℝ) : Prop where
  growth : ∃ C : ℝ, ∀ z ∈ sphere (x:ℂ) t, z.im ≠ 0 → |G z| ≤ C * light z
  witness : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ (a : ℕ → ℝ) (f : ℕ → ℂ → ℂ) (C : ℝ),
    (∀ᶠ n in atTop, 0 ≤ a n ∧ AnalyticOnNhd ℂ (f n) (closedBall (x:ℂ) t) ∧
      f n (liftZ x h) ≠ 0 ∧ ∀ z ∈ sphere (x:ℂ) t,
        z.im ≠ 0 → f n z ≠ 0 → score (a n) (f n) z ≤ C * light z) ∧
    (∀ z ∈ sphere (x:ℂ) t, z.im ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      f n z ≠ 0 → score (a n) (f n) z ≤ G z + ε) ∧
    Tendsto (fun n => score (a n) (f n) (liftZ x h)) atTop (𝓝 (G (liftZ x h)))

theorem Pencil.angular {r : ℝ} (h : Pencil G x t) (hm : Measurable G) (ht : 0 < t)
    (hr : |r| = t) : Integrable (fun θ => G (circleMap x r θ)) turn := by
  obtain ⟨C,hC⟩ := h.growth
  have hn := abs_pos.mp (hr.trans_gt ht)
  apply ((circle_light x hn).const_mul C).mono'
    (hm.comp (continuous_circleMap _ _).measurable).aestronglyMeasurable
  filter_upwards [circle_nonreal x hn] with θ hθ
  rw [Real.norm_eq_abs]
  exact hC _ (hr ▸ circleMap_mem_sphere' x r θ) hθ

theorem Pencil.mean (h : Pencil G x t) (hm : Measurable G) (ht : 0 < t)
    (ha : Tendsto (fun r => G (liftZ x r)) (𝓝[>] 0) (𝓝 A)) :
    2*π*A ≤ ∫ θ, G (circleMap x t θ) ∂turn := by
  refine boundary_arc ht (h.angular hm ht (abs_of_pos ht)) ha ?_
  filter_upwards [h.witness] with r hr
  obtain ⟨a,f,C,hv,hu,hf⟩ := hr
  refine ⟨a,f,fun θ => C*light (circleMap x t θ),
    (circle_light x ht.ne').const_mul C,?_,?_,hf⟩
  · filter_upwards [hv] with n hn
    exact ⟨hn.1,hn.2.1,hn.2.2.1,(circle_nonreal x ht.ne').mono
      (fun θ hθ => hn.2.2.2 _ (circleMap_mem_sphere x ht.le θ) hθ)⟩
  exact (circle_nonreal x ht.ne').mono fun θ hθ =>
    hu _ (circleMap_mem_sphere x ht.le θ) hθ

theorem Pencil.mean_negative (h : Pencil G x t) (hm : Measurable G) (ht : 0 < t)
    (ha : Tendsto (fun r => G (liftZ x r)) (𝓝[>] 0) (𝓝 A)) :
    2*π*A ≤ ∫ θ, G (circleMap x (-t) θ) ∂turn := by
  have hh := circleAverage_neg_radius (f := G) (c := (x:ℂ)) (R := t)
  rw [turn_average,turn_average] at hh
  rw [mul_left_cancel₀ (inv_ne_zero two_pi_pos.ne') hh]
  exact h.mean hm ht ha

end Directions.Mantle
