module

public import Directions.Rigidity.BandGapLengthHausdorff

/-!
# Length diffuseness is stable under weighting, truncation and inverse-Lipschitz maps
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


/-- Finite Hausdorff length implies zero mass, without a measurability condition. -/
def LengthDiffuse (μ : Measure ℂ) : Prop :=
  ∀ S : Set ℂ, μH[1] S ≠ ⊤ → μ S = 0

theorem length_diffuse_of_density [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p) : LengthDiffuse μ := by
  exact fun _ hs => of_not_not fun hp => hs (hausdorff_top h hp)

theorem length_diffuse_ac (h : LengthDiffuse μ) (ha : ν ≪ μ) : LengthDiffuse ν := by
  exact fun S hs => ha (h S hs)

theorem length_diffuse_le (h : LengthDiffuse μ) (ha : ν ≤ t • μ) : LengthDiffuse ν := by
  exact length_diffuse_ac h
    ((Measure.absolutelyContinuous_of_le ha).trans Measure.smul_absolutelyContinuous)

theorem length_diffuse_restrict (h : LengthDiffuse μ) (T : Set ℂ) :
    LengthDiffuse (μ.restrict T) := by
  exact length_diffuse_ac h (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem length_diffuse_map (h : LengthDiffuse μ) (hf : Measurable f)
    (ha : AntilipschitzWith K f) : LengthDiffuse (μ.map f) := by
  intro S hs
  rw [(hf.measurableEmbedding ha.injective).map_apply]
  apply h
  have he := ha.hausdorffMeasure_preimage_le zero_le_one S
  rw [ENNReal.rpow_one] at he
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hs) he

end BandGap

end Directions
