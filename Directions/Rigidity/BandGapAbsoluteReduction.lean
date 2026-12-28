module

public import Directions.Rigidity.BandGapAbsoluteExtract

/-!
# Sharp and general extractions through arc length and zero one-density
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

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α B : ℝ}
variable {γ : Measure ℝ} {κ : ℂ × ℝ → Measure ℂ} {p : ℂ}
variable {φ : ℕ → ℕ} {F : ℕ → PlaneMap}



theorem active_eq_of_pair_ac [IsProbabilityMeasure μ] [IsFiniteMeasure Λ]
    (h : Λ ≪ pairAngles μ) : active μ Λ = Λ := by
  have := pair_probability (μ := μ)
  exact Measure.withDensity_rnDeriv_eq _ _ h

theorem law_absolute [IsProbabilityMeasure μ] [IsFiniteMeasure Λ]
    (h : AngularAbsolute μ Λ) (ha : Λ ≪ pairAngles μ) :
    Λ.map chart ≪ volume ∧ Λ ≪ arcLength := by
  exact ⟨by simpa only [activeSlopes,active_eq_of_pair_ac ha] using h.slope,ha.trans h.pairs⟩

theorem affine_absolute_extract (hg : ∀ i, General (Q i))
    (hsize : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ),
      AffineCloud Q φ F μ C α ∧ AngularControl (moved Q φ F) μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ ∧ AngularAbsolute μ Λ := by
  obtain ⟨φ,F,μ,Λ,C,α,h,ha⟩ := affine_angular hg hsize hc hm
  obtain ⟨κ,hκ⟩ := affine_slope_control h ha
  exact ⟨φ,F,μ,Λ,C,α,κ,h,ha,hκ,affine_absolute h ha⟩

theorem sharp_absolute_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (W : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ), SharpCloud W μ C α ∧ AngularControl W μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ ∧ AngularAbsolute μ Λ := by
  rw [sharp_angular_reduction]
  constructor
  · rintro h ⟨W,μ,Λ,C,α,κ,hw,ha,_⟩
    exact h ⟨W,μ,Λ,C,α,hw,ha⟩
  rintro h ⟨W,μ,Λ,C,α,hw,ha⟩
  obtain ⟨κ,hκ⟩ := sharp_slope_control hw ha
  exact h ⟨W,μ,Λ,C,α,κ,hw,ha,hκ,sharp_absolute hw ha⟩

end BandGap

end Directions
