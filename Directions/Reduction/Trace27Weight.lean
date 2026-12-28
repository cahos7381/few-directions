module

public import Directions.Reduction.Trace27Median

/-!
# The inverse-radius law and arbitrary realized multiples of the central trace
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {γ ρ : Measure ℝ} {k L : ℝ} {a : NNReal}

theorem min_smul (hm : MinAtZero γ) (a : NNReal) : MinAtZero (a • γ) := by
  intro t
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  exact mul_nonneg a.coe_nonneg (hm t)

theorem radius_smul (γ : Measure ℝ) (a : NNReal) : radius (a • γ) = a * radius γ := by
  rw [radius, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rfl

theorem atomless_smul [NullSingletonClass γ] (a : NNReal) :
    NullSingletonClass (a • γ) := by
  constructor
  intro x
  rw [smul_apply, measure_singleton x, smul_zero]

/-- This also handles a realized multiple directly. No transfer of a minimum
over all submeasures to a smaller law is needed. -/
theorem no_multiple_tests [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hl : L ≤ 3 / 2 * radius γ) (ha : 1 ≤ (a : ℝ)) :
    ¬IntervalTests L (a • γ) := by
  have : NullSingletonClass (a • γ) := atomless_smul a
  have he : radius γ ≤ radius (a • γ) := by
    rw [radius_smul]
    exact le_mul_of_one_le_left hd.le ha
  exact no_median_tests (hd.trans_le he) (min_smul hm a)
    (hl.trans (mul_le_mul_of_nonneg_left he (by norm_num)))

/-- The trace associated to a radial probability and central angular density k.
The density is set to zero at x=0, which has probability zero. -/
def radial (k : ℝ) (ρ : Measure ℝ) :=
  ρ.withDensity (fun x : ℝ => ENNReal.ofReal (k / |x|))

theorem radial_finite (hi : Integrable (fun x : ℝ => |x|⁻¹) ρ) :
    IsFiniteMeasure (radial k ρ) := by
  apply isFiniteMeasure_withDensity
  simpa only [div_eq_mul_inv] using (hi.const_mul k).lintegral_lt_top.ne

theorem radial_zero (hz : ρ {0} = 0) : radial k ρ {0} = 0 :=
  withDensity_absolutelyContinuous _ _ hz

theorem radial_integral (hk : 0 ≤ k) (f : ℝ → ℝ) :
    (∫ x, f x ∂radial k ρ) = ∫ x, k / |x| * f x ∂ρ := by
  unfold radial
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (k / |x|)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hk (abs_nonneg x))]

theorem radial_radius [IsProbabilityMeasure ρ] (hz : ρ {0} = 0) (hk : 0 ≤ k) :
    radius (radial k ρ) = k := by
  have hne : ∀ᵐ x ∂ρ, x ≠ 0 := by simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hz
  have he : (fun x : ℝ => k / |x| * |x|) =ᵐ[ρ] fun _ => k :=
    hne.mono fun x hx => div_mul_cancel₀ _ (abs_ne_zero.mpr hx)
  rw [radius, radial_integral hk, integral_congr_ae he, integral_const, probReal_univ, one_smul]

/-- All constants in the trace reduction are explicit. Only the atomless
realization, median condition and inverse-radius integrability are inputs. -/
theorem radial_contradiction [IsProbabilityMeasure ρ] [NullSingletonClass (radial k ρ)]
    (hz : ρ {0} = 0) (hi : Integrable (fun x : ℝ => |x|⁻¹) ρ)
    (hk : 0 < k) (hm : MinAtZero (radial k ρ))
    (hl : L ≤ 3 / 2 * k) (ha : 1 ≤ (a : ℝ)) :
    ¬IntervalTests L (a • radial k ρ) := by
  have : IsFiniteMeasure (radial k ρ) := radial_finite hi
  have hr := radial_radius hz hk.le
  exact no_multiple_tests (by rwa [hr]) hm (by rwa [hr]) ha

end Trace
end Directions
