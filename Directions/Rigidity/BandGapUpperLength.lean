module

public import Directions.Rigidity.BandGapUpperContent

/-!
# A quantitative one-dimensional Hausdorff bound and the vanishing-density complement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


variable {S T : Set ℂ} {n : ℕ}


theorem heavy_length (μ : Measure ℂ) [IsFiniteMeasure μ] (hA : 0 ≤ A) :
    μH[1] (heavySites μ A) ≤ 2 * ENNReal.ofReal A * μ (heavySites μ A) := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := ENNReal.Tendsto.const_mul (ht.const_add (μ (heavySites μ A)))
    (Or.inr (by finiteness : 2 * ENNReal.ofReal A ≠ ⊤))
  rw [add_zero] at he
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact heavy_content μ hA (show 0 < δ from hδ).ne'

theorem heavy_finite (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) :
    μH[1] (heavySites μ n) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by finiteness) (heavy_length μ (Nat.cast_nonneg n))

theorem zero_of_light (h : ∀ n : ℕ, z ∉ heavySites μ n) : ZeroLineDensity μ z := by
  rw [ZeroLineDensity,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, ¬r ≤ n * μ.real (closedBall z r) :=
    not_frequently.mp (h n)
  filter_upwards [ht,self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg measureReal_nonneg hp.le),div_lt_iff₀ hp]
  have hu := (mul_le_mul_of_nonneg_right hn.le
    (measureReal_nonneg (μ:=μ) (s:=closedBall z r))).trans_lt (lt_of_not_ge hr)
  rw [one_div,← div_eq_inv_mul,div_lt_iff₀ he,mul_comm r] at hu
  exact hu

end BandGap

end Directions
