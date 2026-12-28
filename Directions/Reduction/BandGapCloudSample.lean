module

public import Directions.Reduction.BandGapRadiusSupport
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Compactly supported empirical probability measures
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

variable {P : ℕ → Finset ℂ} {S : Finset ℂ} {K : Set ℂ} {B : ℝ}

/-- Probability on the compact carrier formed from a finite sample. -/
def cloudSample (a : ℂ → K) (hs : S.Nonempty) : ProbabilityMeasure K :=
  ⟨(S.card:ℝ≥0∞)⁻¹ • ∑ p ∈ S, Measure.dirac (a p), ⟨by
    rw [_root_.smul_apply, _root_.sum_apply, smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_pos.mpr hs).ne') (by simp)⟩⟩

theorem cloud_integral (a : ℂ → K) (hs : S.Nonempty) (f : K → ℂ) :
    (∫ p, f p ∂(cloudSample a hs : Measure K)) = empirical S (fun p => f (a p)) := by
  change (∫ p, f p ∂((S.card:ℝ≥0∞)⁻¹ • ∑ z ∈ S, Measure.dirac (a z))) = _
  rw [integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, empirical, div_eq_mul_inv, mul_comm]
  simp only [integral_dirac]

theorem cloud_restrict (a : ℂ → K) (hs : S.Nonempty) (f : ℂ → ℂ)
    (ha : ∀ p ∈ S, (a p).val = p) :
    (∫ p, f p.val ∂(cloudSample a hs : Measure K)) = empirical S f := by
  rw [cloud_integral, empirical, empirical]
  exact congrArg (fun z : ℂ => z / S.card) (sum_congr rfl fun p hp => congrArg f (ha p hp))

end BandGap

end Directions
