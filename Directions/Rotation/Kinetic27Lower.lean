module

public import Directions.Rotation.Volterra27Atlas

/-!
# Assumptions for motion on the full slope chart
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


/-- Subtract a vertical intercept, preserving the horizontal coordinate. -/
def lowered (ρ : Measure (ℝ × ℝ)) (a : ℝ) :=
  ρ.map (fun p : ℝ × ℝ => (p.1,p.2-a))

instance lowered_finite {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ] (a : ℝ) :
    IsFiniteMeasure (lowered ρ a) := by unfold lowered; infer_instance

theorem lowered_zero (ρ : Measure (ℝ × ℝ)) : lowered ρ 0 = ρ := by
  have he : (fun p : ℝ × ℝ => (p.1,p.2-0)) = id := by ext <;> simp
  rw [lowered,he,Measure.map_id]

structure Setting (ρ : Measure (ℝ × ℝ)) (Λ γ : Measure ℝ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  horiz : HorizontalBound ρ R
  vert : ∀ᵐ p ∂ρ, |p.2| ≤ R
  axes : ∀ x : ℝ, ρ (Prod.fst ⁻¹' {x}) = 0
  lines : ∀ s b : ℝ, ρ (intercept s ⁻¹' {b}) = 0
  ac : γ ≪ volume
  dominated : γ ≤ Λ
  observed : ObservationBound ρ γ
  screen : ∀ a : ℝ, PlaneScreen (lowered ρ a) Λ
  observe : ∀ a : ℝ, ObservationBound (lowered ρ a) Λ
  tests : ∀ a : ℝ, CutKernel.CutInput (lowered ρ a) Λ univ R

end Directions.Kinetic
