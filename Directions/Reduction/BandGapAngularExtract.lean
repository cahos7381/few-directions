module

public import Directions.Reduction.BandGapAngularAffine

/-!
# Exact sharp reduction and the more general asymptotic direction extraction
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

theorem affine_angular (hg : ∀ i, General (Q i))
    (hsize : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ) (C α : ℝ),
      AffineCloud Q φ F μ C α ∧ AngularControl (moved Q φ F) μ Λ := by
  obtain ⟨ψ,F,μ,C,α,h⟩ := affine_cloud hg hsize hc hm
  obtain ⟨φ,Λ,_,ha,hb⟩ := affine_angular_subsequence h
  exact ⟨ψ ∘ φ,F ∘ φ,μ,Λ,C,α,ha,hb⟩

theorem sharp_angular_subsequence (h : SharpCloud Q μ C α) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ), StrictMono φ ∧
      SharpCloud (Q ∘ φ) μ C α ∧ AngularControl (Q ∘ φ) μ Λ := by
  obtain ⟨φ,Λ,hφ,hl⟩ := direction_subsequence h.cloud.size
    (fun _ he => Eventually.of_forall fun i => sharp_ratio (h.sharp i) he)
  have hh := sharp_subsequence h hφ
  have := h.probability
  have := h.diffuse
  have hn (i) : ((Q ∘ φ) i).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide) (hh.large i))
  exact ⟨φ,Λ,hφ,hh,angular_control hh.cloud (fun i => (hh.regular i).gen)
    hn hh.limit hl hh.line⟩

theorem sharp_angular_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (W : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (C α : ℝ),
          SharpCloud W μ C α ∧ AngularControl W μ Λ := by
  rw [sharp_cloud_reduction]
  constructor
  · rintro h ⟨W,μ,Λ,C,α,hw,_⟩
    exact h ⟨W,μ,C,α,hw⟩
  rintro h ⟨W,μ,C,α,hw⟩
  obtain ⟨φ,Λ,_,ha,hb⟩ := sharp_angular_subsequence hw
  exact h ⟨W ∘ φ,μ,Λ,C,α,ha,hb⟩

end BandGap

end Directions
