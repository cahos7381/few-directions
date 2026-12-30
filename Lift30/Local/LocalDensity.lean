module

public import Lift30.Local.LocalAxis
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Positive continuous reference densities on the rank line and plane

The normalized Cauchy density is only a device for extracting a global
probability limit. It will cancel exactly against each compact test.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

structure RankDensity (ν : Measure X) where
  weight : X → ℝ
  positive : ∀ x, 0 < weight x
  continuous : Continuous weight
  normalized : (∫⁻ x, ENNReal.ofReal (weight x) ∂ν) = 1

def RankDensity.probability {ν : Measure X} (h : RankDensity ν) : ProbabilityMeasure X :=
  ⟨ν.withDensity (fun x => ENNReal.ofReal (h.weight x)),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,h.normalized]⟩⟩

def lineDensity : RankDensity (volume : Measure ℝ) where
  weight := fun x => Real.pi⁻¹*(1+x^2)⁻¹
  positive := fun x => by positivity
  continuous := continuous_const.mul
    ((continuous_const.add (continuous_id.pow 2)).inv₀
      (fun x => (show 0 < 1+(x:ℝ)^2 by positivity).ne'))
  normalized := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_inv_one_add_sq.const_mul Real.pi⁻¹)
      (ae_of_all _ (fun x => by dsimp; positivity)),integral_const_mul,
      integral_univ_inv_one_add_sq,inv_mul_cancel₀ Real.pi_ne_zero,ENNReal.ofReal_one]

def planeDensity : RankDensity rankPlane where
  weight := fun p => lineDensity.weight p.1*lineDensity.weight p.2
  positive := fun p => mul_pos (lineDensity.positive _) (lineDensity.positive _)
  continuous := (lineDensity.continuous.comp continuous_fst).mul
    (lineDensity.continuous.comp continuous_snd)
  normalized := by
    have hm : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (lineDensity.weight p.1*lineDensity.weight p.2)) :=
      ((lineDensity.continuous.comp continuous_fst).mul
        (lineDensity.continuous.comp continuous_snd)).measurable.ennreal_ofReal
    rw [rankPlane,lintegral_prod _ hm.aemeasurable]
    simp only [ENNReal.ofReal_mul (lineDensity.positive _).le,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lineDensity.normalized,mul_one]

end Directions.BandGap.Lift
