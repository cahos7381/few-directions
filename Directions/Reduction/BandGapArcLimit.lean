module

public import Directions.Reduction.BandGapAngularScale

/-!
# Direction limits of mass strictly below two
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Classical Topology ENNReal
variable {Q : ℕ → Finset ℂ} {Λ : Measure ℂ} {φ : ℕ → ℕ}

/-- The signed determinant argument needs no three-halves mass restriction. -/
structure ArcLimit (Q : ℕ → Finset ℂ) (Λ : Measure ℂ) : Prop where
  finite : IsFiniteMeasure Λ
  unit : ∀ᵐ d ∂Λ, ‖d‖ = 1
  mass : Λ.real Set.univ < 2
  weak : DirectionLimit Q Λ

theorem DirectionLaw.arc (h : DirectionLaw Q Λ) : ArcLimit Q Λ :=
  ⟨h.finite,h.unit,lt_of_le_of_lt h.mass (by norm_num),h.weak⟩

theorem ArcLimit.along (h : ArcLimit Q Λ) (hφ : StrictMono φ) : ArcLimit (Q ∘ φ) Λ :=
  ⟨h.finite,h.unit,h.mass,fun f hf => (h.weak f hf).comp hφ.tendsto_atTop⟩

theorem ArcLimit.ratio (h : ArcLimit Q Λ) :
    Tendsto (fun i => directionRatio (Q i)) atTop (𝓝 (Λ.real Set.univ)) := by
  have := h.finite
  simpa [Frost.average,directionRatio] using h.weak (fun _ => 1) continuous_const

theorem ArcLimit.eventual (h : ArcLimit Q Λ) :
    ∀ᶠ i in atTop, directionRatio (Q i) ≤ 2 :=
  h.ratio.eventually_le_const h.mass

end BandGap

end Directions
