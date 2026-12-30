module

public import Directions.Rotation.Kinetic27Rank

/-!
# Half-plane ranks, moving ordinary slices and short steps
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Kinetic Slab Trace Filter MeasureTheory Set
open scoped Topology
variable {ρ : Measure (ℝ × ℝ)} {Λ γ σ : Measure ℝ} {a x R : ℝ} {b : ℝ → ℝ}

theorem jamison_slope_dichotomy [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (ho : ObservationBound ρ σ) (ha : σ ≪ volume)
    (hv : ∀ x : ℝ, ρ (Prod.fst ⁻¹' {x}) = 0)
    (hb : Controlled σ a (fun s => level ρ s (b s))) :
    ∀ᵐ s : ℝ, 0 < lineDensity σ s →
      SlowAt ρ σ b s a ∨ ∀ d : ℝ, ∃ q : ℝ, q ≠ d ∧ FastAt ρ b s q :=
  Kinetic.dichotomy ho ha hv hb

theorem jamison_slope_clock [IsFiniteMeasure Λ] (h : Setting ρ Λ γ R) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ ≪ volume ∧ ObservationBound ρ σ ∧
      (∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) ∧ mass σ ≤ mass Λ :=
  h.clock

theorem jamison_slope_rank [IsProbabilityMeasure ρ] (h : Setting ρ Λ γ R) (s : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    level ρ s (rankLine ρ s x) = x :=
  h.rank s hx

theorem jamison_slope_short [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsFiniteMeasure σ]
    (h : Setting ρ Λ γ R) (ha : 45961/69880 < a)
    (ho : ObservationBound ρ σ) (hc : σ ≪ volume)
    (hl : ∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) {p : ℝ → ℝ}
    (hp : Controlled σ a (fun s => level ρ s (p s))) :
    ∀ᵐ s : ℝ, 0 < lineDensity σ s → Short ρ σ a s (p s) :=
  h.short_ae ha ho hc hl hp

end Directions
