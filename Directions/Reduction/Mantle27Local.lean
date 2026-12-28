module

public import Directions.Reduction.Mantle27Deleted
public import Directions.Reduction.Mantle27Disk

/-!
# One local analytic weight valid for every finite sample
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Wiring Jet Polynomial Plex Spire
open scoped Matrix ComplexConjugate

variable {P D A : Finset ℂ} {x t : ℂ} {d : ℝ} {l : ℕ} {ψ : ℂ → ℂ}

variable {B T R : ℝ} {f : ℝ → ℝ}

theorem project_disk (hR : B*T + B < R) (hx : ‖x‖ ≤ B) (ht : ‖t‖ ≤ T) :
    ‖project t x‖ < R := by
  apply lt_of_le_of_lt _ hR
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((Complex.abs_re_le_norm x).trans hx) ht (norm_nonneg _)
      ((norm_nonneg _).trans hx)
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm x).trans hx

def fieldWeight (P : Finset ℂ) (F : ℂ → ℂ) (z : ℂ) :=
  Complex.exp ((P.card : ℂ) * F z)

theorem fieldWeight_analytic {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 R))
    (P : Finset ℂ) (ht : ‖t‖ < R) : AnalyticAt ℂ (fieldWeight P F) t :=
  (analyticAt_const.mul
    (hF.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using ht)))).cexp

/-- One extension F can be chosen before the sample and all its masks. On each
slope disk of radius T for which the bound holds, it yields a holomorphic
corrected determinant for the full direction polynomial and retained D. -/
theorem DiskField.local_transform (hf : DiskField R f) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) ∧
      (∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z)) ∧
      (∀ x : ℝ, |x| < R → F x = (f x : ℂ)) ∧
      ∀ {B T : ℝ} {P D A : Finset ℂ} {l : ℕ}, B*T + B < R → (∀ x ∈ A, ‖x‖ ≤ B) →
        Regular P → D ⊆ P → A ⊆ D → ∀ (σ : ℂ → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ),
        ∃ G : ℂ → ℂ, (∀ t : ℂ, ‖t‖ ≤ T → AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
          G z = correction (slopeSet A) (fun d => (links A σ d).card) z *
            (maskedMoment P D A l σ (fieldWeight P F) z + Z).det := by
  obtain ⟨F,hF,hs,he⟩ := hf
  refine ⟨F,hF,hs,he,?_⟩
  intro B T P D A l hR hx hp hd ha σ Z
  obtain ⟨G,hG,h⟩ := deleted_transform hp hd ha σ (fieldWeight P F) Z
  exact ⟨G,fun _ ht => hG _ (fun _ hy =>
    fieldWeight_analytic hF P (project_disk hR (hx _ hy) ht)),h⟩

end Directions.Mantle
