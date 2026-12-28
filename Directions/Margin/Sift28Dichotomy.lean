module

public import Directions.Margin.Sift28Marked

/-!
# Sharp-ratio counterexamples split into marked or retained sequences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

/-- The first alternative has vanishing errors, while the second has one pair of
power-law constants for all indices. The second limit need not be isotropic. -/
theorem dichotomy
    (h : ∀ N : ℕ, ∃ S : Finset ℂ, N ≤ S.card ∧ General S ∧
      ((lines S).card : ℝ) ≤ 1.502 * S.card ∧ ¬ Chief S 2) :
    (∃ (P A : ℕ → Finset ℂ) (μ : Measure ℂ) (δ : ℕ → ℝ), Marked P A μ δ) ∨
      ∃ (Q : ℕ → Finset ℂ) (ν : Measure ℂ) (C α : ℝ), Retained Q ν C α := by
  obtain ⟨P,μ,hP⟩ := normalized_sequence h
  by_cases ha : ∀ k, ∃ᶠ i in atTop, Abundant (P i) (tolerance k)
  · obtain ⟨Q,A,hQ⟩ := marked_of_abundant hP ha
    exact Or.inl ⟨Q,A,μ,tolerance,hQ⟩
  obtain ⟨k,hk⟩ := not_forall.mp ha
  exact Or.inr (retained_of_rare hP hk)

end Directions.BandGap.Sift
