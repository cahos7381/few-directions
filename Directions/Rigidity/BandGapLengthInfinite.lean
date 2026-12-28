module

public import Directions.Rigidity.BandGapLengthDiameter

/-!
# Zero one-dimensional density forces infinite length on every positive-mass set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ξ : Measure ℂ} {S T : Set ℂ} {p : ℂ} {C u r : ℝ}


/-- The comparison property of Hausdorff one-measure. -/
def LengthDominates (ξ : Measure ℂ) :=
  ∀ (ν : Measure ℂ) (r : ℝ≥0∞), 0 < r →
    (∀ T : Set ℂ, ediam T ≤ r → ν T ≤ ediam T) → ν ≤ ξ

theorem length_scaled [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p) (hξ : LengthDominates ξ)
    (hC : 0 < C) (S : Set ℂ) : ENNReal.ofReal C * μ S ≤ ξ S := by
  have hc : S ≤ᵐ[μ] ⋃ q : PosRat, S ∩ smallLinear μ C (ratVal q) := by
    filter_upwards [h] with p hp hps
    obtain ⟨q,hq⟩ := small_linear_cover hp hC
    exact Set.mem_iUnion.mpr ⟨q,hps,hq⟩
  refine (mul_le_mul_right (measure_mono_ae hc) _).trans ?_
  rw [(small_linear_directed μ S C).measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro q
  have hq : 0 < ratVal q := q.property
  have hν := hξ (ENNReal.ofReal C • μ.restrict (smallLinear μ C (ratVal q)))
    (ENNReal.ofReal (ratVal q)) (ENNReal.ofReal_pos.mpr hq)
    (fun _ => small_linear_diameter hC hq) S
  rw [smul_apply,smul_eq_mul] at hν
  exact (mul_le_mul_right (Measure.le_restrict_apply _ _) _).trans hν

theorem positive_infinite_length [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p) (hξ : LengthDominates ξ)
    (hp : μ S ≠ 0) : ξ S = ⊤ := by
  apply top_unique
  rw [← ENNReal.top_mul hp, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
  apply iSup_le
  intro n
  by_cases hn : n = 0
  · simp [hn]
  simpa only [ENNReal.ofReal_natCast] using
    length_scaled h hξ (show 0 < (n : ℝ) by positivity) S

end BandGap

end Directions
