module

public import Directions.Rigidity.BandGapProjectionTail

/-!
# An integrated bound for pairs whose first endpoint has an exact partner
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}


def matchedPairs (K : Set ℂ) (a e v D : ℝ) :=
  {w : ℂ × ℂ | w.1 ∈ partnerRegion K a e 0 ∧
    |lineHeight v w.1 - lineHeight v w.2| ≤ a*D}

theorem matched_measurable (hK : IsCompact K) (a e v D : ℝ) :
    MeasurableSet (matchedPairs K a e v D) :=
  (measurable_fst (partner_region_closed hK a e 0).measurableSet).inter
    (isClosed_le (((line_height_continuous v).comp continuous_fst).sub
      ((line_height_continuous v).comp continuous_snd)).abs continuous_const).measurableSet

theorem matched_mass [IsProbabilityMeasure μ] [IsFiniteMeasure γ]
    (hK : IsCompact K) (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hd : 0 < d) (hu : d ≤ D)
    (he : |v-e| = d) (hf : FlatGap γ e d) :
    (μ.prod μ).real (matchedPairs K a e v D) ≤ 153*D/d*window γ v (d/2) := by
  have hD := hd.trans_le hu
  have h₀ : 0 ≤ window γ v (d/2) := measureReal_nonneg
  have hx (z : ℂ) := projection_long_bound h₀ (partner_rows hv ha hd he hf) ha hd hu (lineHeight v z)
  have hi : (μ.prod μ) (matchedPairs K a e v D) ≤
      ENNReal.ofReal (153*D/d*window γ v (d/2)) := by
    rw [Measure.prod_apply_symm (matched_measurable hK a e v D)]
    conv_rhs => rw [← mul_one (ENNReal.ofReal _),← measure_univ (μ:=μ),← lintegral_const]
    refine lintegral_mono fun z => ?_
    have hw := ENNReal.ofReal_le_ofReal (hx z)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hw
    exact hw
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end BandGap

end Directions
