module

public import Directions.Rigidity.BandGapLengthDiffuse
public import Directions.Reduction.FrostProjection

/-!
# Nonreal projection of all controlled point weights preserves length diffuseness
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ξ Λ ν ω η : Measure ℂ} {S T : Set ℂ} {p : ℂ} {C u r : ℝ}


open scoped NNReal
variable {v : ℂ} {K : ℝ≥0} {f : ℂ → ℂ} {t : ℝ≥0∞}


theorem nonreal_antilipschitz (hv : v.im ≠ 0) :
    AntilipschitzWith (Frost.gain v).toNNReal (Plex.project v) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [Real.coe_toNNReal _ (show 0 ≤ Frost.gain v by unfold Frost.gain; positivity),
    dist_eq_norm,dist_eq_norm]
  have h := Frost.gain_bound hv y x
  rw [Frost.gap_symm] at h
  exact h

theorem length_project (h : LengthDiffuse μ) (hv : v.im ≠ 0) :
    LengthDiffuse (μ.map (Plex.project v)) := by
  exact length_diffuse_map h (by unfold Plex.project; fun_prop) (nonreal_antilipschitz hv)

theorem length_project_local (h : LengthDiffuse μ) (hv : v.im ≠ 0)
    (ha : ν ≪ μ) (hb : ω ≪ ν.map (Plex.project v)) : LengthDiffuse ω := by
  exact length_diffuse_ac (length_project (length_diffuse_ac h ha) hv) hb

theorem length_project_cut (h : LengthDiffuse μ) (hv : v.im ≠ 0)
    (ha : ν ≤ t • μ) (S T : Set ℂ) :
    LengthDiffuse (((ν.restrict S).map (Plex.project v)).restrict T) := by
  exact length_diffuse_restrict
    (length_project (length_diffuse_restrict (length_diffuse_le h ha) S) hv) T

end BandGap

end Directions
