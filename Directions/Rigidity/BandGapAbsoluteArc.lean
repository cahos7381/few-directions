module

public import Directions.Rigidity.BandGapAbsoluteTurn

/-!
# Arc length dominates the active law on the whole code circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal
open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α B : ℝ}
variable {γ : Measure ℝ} {κ : ℂ × ℝ → Measure ℂ} {p : ℂ}
variable {φ : ℕ → ℕ} {F : ℕ → PlaneMap}


open scoped Real


theorem wrap_volume_absolute : (volume : Measure ℝ).map wrap ≪ arcLength := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hz
  rw [arcLength,Measure.map_apply turn_measurable hs,
    Measure.restrict_apply (turn_measurable hs)] at hz
  let T := ((circleMap 0 1) ⁻¹' S ∩ Set.Ioc 0 (2*π)) ∩ {θ | 1 + Real.cos θ ≠ 0}
  let f := fun θ : ℝ => Real.sin θ / (1 + Real.cos θ)
  have hT : volume T = 0 := measure_mono_null Set.inter_subset_left hz
  have hf : DifferentiableOn ℝ f T := by
    intro θ hθ
    exact (Real.differentiableAt_sin.div
      ((differentiableAt_const _).add Real.differentiableAt_cos) hθ.2).differentiableWithinAt
  rw [Measure.map_apply wrap_measurable hs]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hf hT)
  intro x hx
  obtain ⟨θ,hθ,he⟩ := wrap_turn x
  obtain ⟨hp,hq⟩ := turn_chart x θ he
  exact ⟨θ,⟨⟨by simpa only [Set.mem_preimage,he] using hx,hθ⟩,hp⟩,hq⟩

theorem active_arc_absolute (ha : AngularControl Q μ Λ)
    (hac : activeSlopes μ Λ ≪ volume) : active μ Λ ≪ arcLength := by
  rw [← wrap_active ha]
  exact (hac.map wrap_measurable).trans wrap_volume_absolute

end BandGap

end Directions
