module

public import Directions.Rigidity.BandGapLengthCarried

/-!
# The projected mass left over by a maximizing submeasure is length diffuse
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


variable {ν ω η ξ : Measure ℂ} {S T : Set ℂ} {v : ℂ} {t : ℝ≥0∞}


theorem sharp_length (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    LengthDiffuse μ := by
  have := h.probability
  have := h.diffuse
  exact length_diffuse_of_density (sharp_absolute h ha).zero

theorem affine_length (h : AffineCloud Q φ F μ C α)
    (ha : AngularControl (moved Q φ F) μ Λ) : LengthDiffuse μ := by
  have := h.probability
  have := h.diffuse
  exact length_diffuse_of_density (affine_absolute h ha).zero

theorem sharp_length_cut (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ)
    (hv : v.im ≠ 0) (hn : ν ≤ t • μ) (S T : Set ℂ) :
    LengthDiffuse (((ν.restrict S).map (Plex.project v)).restrict T) := by
  exact length_project_cut (sharp_length h ha) hv hn S T

theorem length_residual (h : LengthDiffuse μ) (hv : v.im ≠ 0)
    (hn : ν ≤ t • μ) (ξ : Measure ℂ) (T : Set ℂ) :
    LengthDiffuse (((ν - ξ).map (Plex.project v)).restrict T) := by
  exact length_diffuse_restrict (length_project
    (length_diffuse_le h (Measure.sub_le.trans hn)) hv) T

theorem length_residual_zero (h : LengthDiffuse μ) (hv : v.im ≠ 0)
    (hn : ν ≤ t • μ) (ξ : Measure ℂ) (T : Set ℂ)
    (hc : LengthCarried η) (ha : ((ν - ξ).map (Plex.project v)).restrict T ≪ η) :
    ((ν - ξ).map (Plex.project v)).restrict T = 0 := by
  exact diffuse_ac_carried_zero (length_residual h hv hn ξ T) hc ha

end BandGap

end Directions
