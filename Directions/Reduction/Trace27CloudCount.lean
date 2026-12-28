module

public import Directions.Reduction.Trace27SampleLimit
public import Directions.Reduction.BandGapCloudWitness
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Counting both coordinates of a normalized planar empirical sample
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap
open scoped Topology Classical ENNReal

variable {P : Finset ℂ} {o : ℂ} {U : Set (ℝ × ℝ)} {V : Set Chord.Pair}

def empiricalLaw (o : ℂ) (hp : P.Nonempty) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(P.card:ℝ≥0∞)⁻¹ • ∑ p ∈ P, Measure.dirac (axis o p), ⟨by
    rw [_root_.smul_apply, _root_.sum_apply,smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Finset.card_pos.mpr hp).ne') (by simp)⟩⟩

theorem empirical_lintegral (o : ℂ) (hp : P.Nonempty) (f : ℝ × ℝ → ENNReal) :
    (∫⁻ z,f z ∂(empiricalLaw o hp : Measure (ℝ × ℝ))) =
      (P.card:ℝ≥0∞)⁻¹ * ∑ p ∈ P, f (axis o p) := by
  change (∫⁻ z, f z ∂((P.card:ℝ≥0∞)⁻¹ • ∑ p ∈ P, Measure.dirac (axis o p))) = _
  rw [lintegral_smul_measure,lintegral_finsetSum_measure,smul_eq_mul]
  simp only [lintegral_dirac]

theorem empirical_integral (o : ℂ) (hp : P.Nonempty) (f : ℝ × ℝ → ℂ) :
    (∫ z,f z ∂(empiricalLaw o hp : Measure (ℝ × ℝ))) =
      empirical P (fun p => f (axis o p)) := by
  change (∫ z, f z ∂((P.card:ℝ≥0∞)⁻¹ • ∑ p ∈ P, Measure.dirac (axis o p))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,empirical,div_eq_mul_inv,mul_comm]
  simp only [integral_dirac]

theorem empirical_mass (o : ℂ) (hp : P.Nonempty) (hu : MeasurableSet U) :
    (empiricalLaw o hp : Measure (ℝ × ℝ)).real U = fraction (picked P o U).card P.card := by
  rw [Measure.real,← lintegral_indicator_one hu,empirical_lintegral]
  simp only [indicator_apply,Pi.one_apply,Finset.sum_boole,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,picked,fraction,div_eq_mul_inv,mul_comm]

def pairPicked (P : Finset ℂ) (o : ℂ) (V : Set Chord.Pair) :=
  (P ×ˢ P).filter fun e => (axis o e.1,axis o e.2) ∈ V

theorem empirical_pair (o : ℂ) (hp : P.Nonempty) (hv : MeasurableSet V) :
    ((empiricalLaw o hp : Measure (ℝ × ℝ)).prod (empiricalLaw o hp : Measure (ℝ × ℝ))).real V =
      fractionSq (pairPicked P o V).card P.card := by
  rw [Measure.real,← lintegral_indicator_one hv,lintegral_prod _
    (measurable_one.indicator hv).aemeasurable,empirical_lintegral]
  simp_rw [empirical_lintegral,← Finset.mul_sum]
  have he : (∑ p ∈ P, ∑ q ∈ P,V.indicator (1 : Chord.Pair → ENNReal) (axis o p,axis o q)) =
      ((pairPicked P o V).card:ℝ≥0∞) := by
    rw [pairPicked,← Finset.sum_boole,Finset.sum_product]
    simp only [indicator_apply,Pi.one_apply]
  rw [he]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,fractionSq]
  ring

end SampleScreen

end Trace
end Directions
