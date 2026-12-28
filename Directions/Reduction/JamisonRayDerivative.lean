module

public import Directions.Reduction.Mantle27Adjust
public import Directions.Reduction.Mantle27Ray

/-!
# Projected-cap adjustment and the normal derivative of the directional logarithm
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter Set Mantle Wiring Jet Plex Spire
open scoped Topology Matrix

theorem jamison_projection_adjust {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {π : Ω → Y} {z : Ω → ℝ} {f r : Y → ℝ}
    (h : Projects μ π z f) (hπ : Measurable π) (hz : Fraction μ z)
    (hf : Fraction (μ.map π) f) (hr : Fraction (μ.map π) r) :
    ∃ w, Fraction μ w ∧ Projects μ π w r ∧
      (∫ x, |w x - z x| ∂μ) = ∫ y, |f y - r y| ∂μ.map π :=
  h.adjust_exactly hπ hz hf hr

theorem jamison_field_transform {R : ℝ} {f : ℝ → ℝ} (hf : DiskField R f) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) ∧
      (∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z)) ∧
      (∀ x : ℝ, |x| < R → F x = (f x : ℂ)) ∧
      ∀ {B T : ℝ} {P D A : Finset ℂ} {l : ℕ}, B*T + B < R → (∀ x ∈ A, ‖x‖ ≤ B) →
        Regular P → D ⊆ P → A ⊆ D → ∀ (σ : ℂ → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ),
        ∃ G : ℂ → ℂ, (∀ t : ℂ, ‖t‖ ≤ T → AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
          G z = correction (slopeSet A) (fun d => (links A σ d).card) z *
            (maskedMoment P D A l σ (fieldWeight P F) z + Z).det :=
  hf.local_transform

theorem jamison_ray_derivative (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ s : ℝ, Integrable (rayLog s 0) μ ∧
      Tendsto (fun h => (rayPotential μ s h-rayPotential μ s 0)/(Real.pi*h))
        (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume s).toReal)) :=
  ray_normal_ae μ

theorem jamison_ray_difference (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ s : ℝ, ∀ β : ℝ, Tendsto (fun h =>
      (β*(rayPotential μ s h-rayPotential μ s 0) - (rayPotential ν s h-rayPotential ν s 0))/
      (Real.pi*h)) (𝓝[>] 0)
      (𝓝 (β*(μ.rnDeriv volume s).toReal-(ν.rnDeriv volume s).toReal)) := by
  filter_upwards [ray_normal_ae μ,ray_normal_ae ν] with s h₁ h₂
  intro β
  simpa only [sub_div, mul_div_assoc] using (h₁.2.const_mul β).sub h₂.2

end Directions
