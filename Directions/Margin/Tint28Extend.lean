module

public import Directions.Margin.Tint28Joint

/-!
# Testing any Borel choice of unit colours by continuous colours
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}
open MeasureTheory Filter
open scoped Topology ENNReal
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {Q : ℕ → Finset ℂ}


def total (μ : Measure ℂ) (Z : ℂ × ℂ → ℂ) := ∫ x, ∫ y, corr Z (x,y) ∂μ ∂μ

theorem total_eq (hu : ∀ w, ‖Z w‖ = 1) (hz : Measurable Z) :
    total μ Z = ∫ p, corr Z p ∂μ.prod μ :=
  (integral_prod _ (corr_integrable hu hz)).symm

theorem extend_to_unit {L : ℝ}
    (h : ∀ W : ℂ × ℂ → ℂ, (∀ w, ‖W w‖ = 1) → Continuous W → -total μ W ≤ L)
    (hu : ∀ w, ‖Z w‖ = 1) (hz : Measurable Z) :
    -total μ Z ≤ L := by
  obtain ⟨G,hc,hg,ht⟩ := simultaneous μ hu hz
  have hs : Tendsto (fun n => ∫ p, corr (G n) p ∂μ.prod μ) atTop
      (𝓝 (∫ p, corr Z p ∂μ.prod μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (corr_cont (hg n) (hc n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact phase_norm (hg n) _)
      ht
  rw [total_eq hu hz]
  apply le_of_tendsto hs.neg
  refine Eventually.of_forall fun n => ?_
  rw [←total_eq (hg n) (hc n).measurable]
  exact h _ (hg n) (hc n)

end BandGap.Tint

end Directions
