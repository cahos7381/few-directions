module

public import Directions.Margin.Rank28Finite
public import Directions.Rigidity.Trace27LayerPair
public import Directions.Reduction.Trace27Conclusion
public import Directions.Reduction.BandGapTangentIsolated
public import Directions.Rigidity.BandGapSlopesMarginal

/-!
# The rank identity with a nonnegative weight
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

variable {γ : Measure ℝ} [IsFiniteMeasure γ]

def weight (γ : Measure ℝ) (p : ℝ × ℝ) : ENNReal := ENNReal.ofReal (1+pair γ p)

theorem pair_meas (γ : Measure ℝ) [IsFiniteMeasure γ] : Measurable (pair γ) := by
  have h : Monotone (rank γ) := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have hm : Measurable (mark γ) := vector_cont.measurable.comp (h.measurable.div_const _)
  unfold pair
  fun_prop

theorem product_gap (hi : Integrable id γ) :
    Integrable len (γ.prod γ) := ((hi.comp_snd γ).sub (hi.comp_fst γ)).abs

theorem product_color (hi : Integrable id γ) :
    Integrable (fun p => len p * pair γ p) (γ.prod γ) := by
  apply (product_gap hi).mono'
  · apply Measurable.aestronglyMeasurable
    exact (show Measurable len by unfold len;fun_prop).mul (pair_meas γ)
  exact ae_of_all _ fun p => by
    rw [Real.norm_eq_abs,abs_mul,len,abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pair_bound γ p)

theorem product_value [NullSingletonClass γ] (hi : Integrable id γ) :
    (∫ p, len p * pair γ p ∂γ.prod γ) = -(∫ p, len p ∂γ.prod γ) / 3 := by
  rw [integral_prod _ (product_color hi),integral_prod _ (product_gap hi)]
  have h (x y : ℝ) : len (x,y) = |x-y| := abs_sub_comm y x
  simp_rw [h]
  exact finite_rank hi

theorem weighted_value [NullSingletonClass γ] (hi : Integrable id γ) :
    (∫⁻ p, weight γ p * ENNReal.ofReal (len p) ∂γ.prod γ) =
      ENNReal.ofReal (2/3) * ∫⁻ p, ENNReal.ofReal (len p) ∂γ.prod γ := by
  have h₀ (p : ℝ × ℝ) : 0 ≤ len p := abs_nonneg _
  have h₁ (p : ℝ × ℝ) : 0 ≤ 1+pair γ p := by linarith [(abs_le.mp (pair_bound γ p)).1]
  have he (p : ℝ × ℝ) : weight γ p * ENNReal.ofReal (len p) =
      ENNReal.ofReal (len p + len p * pair γ p) := by
    rw [weight,← ENNReal.ofReal_mul (h₁ p)]
    congr 1
    ring
  simp_rw [he]
  have hi' := product_gap hi
  have ht := product_color hi
  have hp : 0 ≤ᵐ[γ.prod γ] (fun p => len p+len p * pair γ p) :=
    ae_of_all _ (fun p => by simpa [mul_add] using mul_nonneg (h₀ p) (h₁ p))
  have hi₀ : Integrable (fun p => len p+len p * pair γ p) (γ.prod γ) := hi'.add ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi₀ hp,
    ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ h₀),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3),integral_add hi' ht,product_value hi]
  congr 1
  ring

end Directions.Rank28
