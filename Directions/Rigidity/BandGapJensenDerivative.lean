module

public import Directions.Rigidity.BandGapJensenExcess

/-!
# A local comparison of Jensen excesses yields a pointwise density bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ξ ω η : Measure ℂ} {z w v : ℂ} {D t : ℝ≥0∞}
variable {r s R a u B C : ℝ} {S T : Set ℂ}


/-- Comparison is only needed along arbitrarily small radii, with no uniform
sequence across centers. -/
def CompareExcessAt (ω η : Measure ℂ) (z : ℂ) (D : ℝ≥0∞) : Prop :=
  ∃ᶠ r : ℝ in 𝓝[>] 0,
    diskExcess ω z r ≠ ⊤ ∧ diskExcess ω z r ≤ D * diskExcess η z r

theorem disk_excess_smul (ω : Measure ℂ) (z : ℂ) (r : ℝ) (ht : t ≠ ⊤) :
    diskExcess (t • ω) z r = t * diskExcess ω z r := by
  simp only [diskExcess,smul_apply,smul_eq_mul,lintegral_const_mul' _ _ ht]

theorem small_ball_ratio [IsFiniteMeasure ω] (hz : z ∈ live ω) (hD : D ≠ ⊤)
    (h : Tendsto (fun r : ℝ => η (closedBall z r) / ω (closedBall z r))
      (𝓝[>] 0) (𝓝 (η.rnDeriv ω z))) (ht : D * η.rnDeriv ω z < t) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, D * η (closedBall z r) ≤ (t • ω) (closedBall z r) := by
  filter_upwards [(ENNReal.Tendsto.const_mul h (Or.inr hD)).eventually (gt_mem_nhds ht),
    self_mem_nhdsWithin] with r hr hp
  have h₀ : ω (closedBall z r) ≠ 0 :=
    ((hz r hp).trans_le (measure_mono ball_subset_closedBall)).ne'
  have hb := mul_le_mul_left hr.le (ω (closedBall z r))
  simpa only [mul_assoc,ENNReal.div_mul_cancel h₀ (measure_ne_top _ _),smul_apply,
    smul_eq_mul] using hb

theorem excess_derivative [IsFiniteMeasure ω] (hz : z ∈ live ω) (hD : D ≠ ⊤)
    (h : Tendsto (fun r : ℝ => η (closedBall z r) / ω (closedBall z r))
      (𝓝[>] 0) (𝓝 (η.rnDeriv ω z))) (hu : CompareExcessAt ω η z D) :
    1 ≤ D * η.rnDeriv ω z := by
  by_contra! hh
  obtain ⟨t,ht,ht'⟩ := exists_between hh
  have ht₀ : t ≠ ⊤ := ne_top_of_lt ht'
  have hb := disk_excess_compare hD (small_ball_ratio hz hD h ht)
  obtain ⟨r,⟨hf,hle⟩,he,hr⟩ := (hu.and_eventually (hb.and self_mem_nhdsWithin)).exists
  rw [disk_excess_smul _ _ _ ht₀] at he
  have hlt := ENNReal.mul_lt_mul_left (disk_excess_positive hz hr).ne' hf ht'
  rw [one_mul] at hlt
  exact hlt.not_ge (hle.trans he)

end BandGap

end Directions
