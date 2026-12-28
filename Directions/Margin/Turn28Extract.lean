module

public import Directions.Margin.Turn28Retained

/-!
# A single coordinate choice for the retained sequence
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.Turn28

open BandGap BandGap.Sift Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {P : Finset ℂ} {p u : ℂ} {C α : ℝ} {φ : ℕ → ℕ}


/-- A fixed rotation of one subsequence preserves the power law with its original
constants, and makes both finite vertical chords and a limiting vertical atom absent. -/
theorem coordinate (h : Retained Q μ C α) :
    ∃ (φ : ℕ → ℕ) (u : ℂ) (Λ : Measure ℂ), StrictMono φ ∧ ‖u‖ = 1 ∧
      DirectionLimit (Q ∘ φ) Λ ∧
      Retained (push u ∘ (Q ∘ φ)) (spin u μ) C α ∧
      IsFiniteMeasure (spin (u^2) Λ) ∧ (∀ᵐ d ∂spin (u^2) Λ, ‖d‖ = 1) ∧
      (spin (u^2) Λ).real Set.univ ≤ 1.5204 ∧
      DirectionLimit (push u ∘ (Q ∘ φ)) (spin (u^2) Λ) ∧
      (∀ᵐ d ∂spin (u^2) Λ, d ≠ -1) := by
  obtain ⟨φ,Λ,hφ,hl,hf,hm,ha⟩ := OpenAngle28.compact h.size (OpenAngle28.upper h.ratio)
  obtain ⟨u,hu,hs,hn⟩ := choose (Q ∘ φ) Λ
  exact ⟨φ,u,Λ,hφ,hu,hl,rotate (subsequence h hφ) hu hs,transfer hu ha hm hl hn⟩

theorem extract (h : Retained Q μ C α) :
    ∃ (Q' : ℕ → Finset ℂ) (μ' Λ' : Measure ℂ), Retained Q' μ' C α ∧
      IsFiniteMeasure Λ' ∧ (∀ᵐ d ∂Λ', ‖d‖ = 1) ∧ Λ'.real Set.univ ≤ 1.5204 ∧
      DirectionLimit Q' Λ' ∧ (∀ᵐ d ∂Λ', d ≠ -1) := by
  obtain ⟨φ,u,Λ,_,_,_,he⟩ := coordinate h
  exact ⟨_,_,_,he⟩

theorem avoid (h : Retained Q μ C α) :
    ∃ (Q' : ℕ → Finset ℂ) (μ' Λ' : Measure ℂ) (C' α' : ℝ), Retained Q' μ' C' α' ∧
      IsFiniteMeasure Λ' ∧ (∀ᵐ d ∂Λ', ‖d‖ = 1) ∧ Λ'.real Set.univ ≤ 1.5204 ∧
      DirectionLimit Q' Λ' ∧ (∀ᵐ d ∂Λ', d ≠ -1) := by
  obtain ⟨Q',μ',Λ',he⟩ := extract h
  exact ⟨Q',μ',Λ',C,α,he⟩

end Directions.Turn28
