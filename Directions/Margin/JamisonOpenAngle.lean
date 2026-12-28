module

public import Directions.Margin.OpenAngle28Planar

/-!
# Slope absolute continuity under arbitrary finite direction caps
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter BandGap Trace Trace.SampleScreen OpenAngle28
open scoped Classical Topology ENNReal
variable {Q : ℕ → Finset ℂ} {μ : Measure ℂ} {B c : ℝ}
variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem jamison_angle_from_cap
    (hg : ∀ i, General (Q i)) (hp : ∀ i, 0 < (Q i).card)
    (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (hm : Upper Q c)
    (he : EmpiricalLimit Q μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ) (γ : Measure ℝ),
      StrictMono φ ∧ DirectionLimit (Q ∘ φ) Λ ∧ IsFiniteMeasure Λ ∧ Λ.real Set.univ ≤ c ∧
      (∀ p, Accumulates (Q ∘ φ) p → visible μ p ≤ Λ) ∧
      IsFiniteMeasure γ ∧ γ.real Set.univ ≤ c ∧ (∀ p ∈ live μ, μ.map (slope p) ≤ γ) ∧
      γ ≪ volume ∧ pairSlopes μ ≪ volume ∧ ObservationBound (centered μ 0) γ :=
  extract_upper hg hp hs hb hm he hl hn

theorem jamison_colour_from_cap
    (hg : ∀ i, General (Q i)) (hp : ∀ i, 0 < (Q i).card)
    (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (hm : Upper Q c)
    (he : EmpiricalLimit Q μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ) :
    ∃ Z : ℂ × ℂ → ℂ, Measurable Z ∧ (∀ x, ‖Z x‖ = 1) ∧
      (∫ p, ∫ q, (Z (p,code (p-q)) * conj (Z (q,code (p-q)))).re ∂μ ∂μ) = -(1/3) :=
  planar_upper hg hp hs hb hm he hl hn

end Directions
