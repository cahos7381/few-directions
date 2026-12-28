module

public import Directions.Margin.Turn28Extract
public import Directions.Margin.JamisonMarkedResidual

/-!
# Orienting a retained sequence by one fixed rotation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap BandGap.Sift Turn28 MeasureTheory Filter
open scoped Classical Topology ENNReal
variable {Q : ℕ → Finset ℂ} {μ : Measure ℂ} {C α : ℝ}

theorem jamison_turn_coordinate (h : Retained Q μ C α) :
    ∃ (φ : ℕ → ℕ) (u : ℂ) (Λ : Measure ℂ), StrictMono φ ∧ ‖u‖ = 1 ∧
      DirectionLimit (Q ∘ φ) Λ ∧
      Retained (push u ∘ (Q ∘ φ)) (spin u μ) C α ∧
      IsFiniteMeasure (spin (u^2) Λ) ∧ (∀ᵐ d ∂spin (u^2) Λ, ‖d‖ = 1) ∧
      (spin (u^2) Λ).real Set.univ ≤ 1.5204 ∧
      DirectionLimit (push u ∘ (Q ∘ φ)) (spin (u^2) Λ) ∧
      (∀ᵐ d ∂spin (u^2) Λ, d ≠ -1) :=
  Turn28.coordinate h

theorem jamison_turn_extract (h : Retained Q μ C α) :
    ∃ (Q' : ℕ → Finset ℂ) (μ' Λ' : Measure ℂ), Retained Q' μ' C α ∧
      IsFiniteMeasure Λ' ∧ (∀ᵐ d ∂Λ', ‖d‖ = 1) ∧ Λ'.real Set.univ ≤ 1.5204 ∧
      DirectionLimit Q' Λ' ∧ (∀ᵐ d ∂Λ', d ≠ -1) :=
  Turn28.extract h

end Directions
