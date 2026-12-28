module

public import Directions.Reduction.BandGapAngularRatio

/-!
# Compactness of the unnormalized direction law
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

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

/-- No general-position assumption is needed for this compactness step. -/
theorem direction_subsequence (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ), StrictMono φ ∧ DirectionLaw (Q ∘ φ) Λ := by
  obtain ⟨ψ,c,hψ,hc,hp,hr⟩ := extract_ratio hs hm
  obtain ⟨σ,μ,hσ,hμ,hl⟩ := extract_codes (Q := Q ∘ ψ) hp
  exact ⟨ψ ∘ σ,ENNReal.ofReal c • μ,hψ.comp hσ,
    scale_limit (Q := Q ∘ (ψ ∘ σ)) (fun i => hp (σ i)) hl
      (hr.comp hσ.tendsto_atTop) hc⟩

end BandGap

end Directions
