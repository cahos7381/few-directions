module

public import Directions.Margin.OpenAngle28Extract

/-!
# The planar label for a bounded empirical limit of general-position samples
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.OpenAngle28

open BandGap Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {γ : Measure ℝ} {p : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem planar_upper
    (hg : ∀ i, General (Q i)) (hp : ∀ i, 0 < (Q i).card)
    (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (hm : Upper Q c)
    (he : EmpiricalLimit Q μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ) :
    ∃ Z : ℂ × ℂ → ℂ, Measurable Z ∧ (∀ x, ‖Z x‖ = 1) ∧
      (∫ p, ∫ q, (Z (p,code (p-q)) * conj (Z (q,code (p-q)))).re ∂μ ∂μ) = -(1/3) := by
  obtain ⟨_,_,γ,_,_,_,_,_,hγ,_,_,_,ha,ho⟩ := extract_upper hg hp hs hb hm he hl hn
  obtain ⟨x,hx⟩ := card_pos.mp (hp 0)
  exact Rank28.exists_planar ((norm_nonneg x).trans (hb 0 x hx))
    (bounded (Tint.bounded (fun i => card_pos.mp (hp i)) hb he)) ho ha hn

theorem planar
    (hg : ∀ i, General (Q i)) (hp : ∀ i, 0 < (Q i).card)
    (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (hm : ∀ i, ((lines (Q i)).card : ℝ) ≤ c * (Q i).card)
    (he : EmpiricalLimit Q μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ) :
    ∃ Z : ℂ × ℂ → ℂ, Measurable Z ∧ (∀ x, ‖Z x‖ = 1) ∧
      (∫ p, ∫ q, (Z (p,code (p-q)) * conj (Z (q,code (p-q)))).re ∂μ ∂μ) = -(1/3) :=
  planar_upper hg hp hs hb (upper hm) he hl hn

end Directions.OpenAngle28
