module

public import Lift30.Local.LocalGraph
/-!
# Cesàro averages of probability measures and invariance of limits

The ambient space need not be compact. Compactness can instead be
supplied by the fixed base marginal of a skew product.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def lawAverage (m : ℕ → ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((↑(n+1):ENNReal)⁻¹ • ∑ i ∈ Finset.range (n+1), (m i : Measure X)),⟨by
    rw [smul_apply,sum_apply]
    simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩⟩

theorem lawAverage_apply (m : ℕ → ProbabilityMeasure X) (n : ℕ) (A : Set X) :
    (lawAverage m n : Measure X) A =
      (↑(n+1):ENNReal)⁻¹ * ∑ i ∈ Finset.range (n+1), (m i : Measure X) A := by
  rw [lawAverage,ProbabilityMeasure.coe_mk,smul_apply,sum_apply,smul_eq_mul]

theorem lawAverage_map (m : ℕ → ProbabilityMeasure X) (n : ℕ)
    {T : X → Y} (hT : Measurable T) :
    (lawAverage m n).map T = lawAverage (fun i => (m i).map T) n := by
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply hT hA,lawAverage_apply]

theorem lawAverage_const (m : ProbabilityMeasure X) (n : ℕ) :
    lawAverage (fun _ => m) n = m := by
  apply ProbabilityMeasure.toMeasure_injective
  ext A _
  rw [lawAverage_apply,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]

theorem probability_map_comp (m : ProbabilityMeasure X) {Z : Type*} [MeasurableSpace Z]
    {T : X → Y} {S : Y → Z} (hT : Measurable T) (hS : Measurable S) :
    (m.map T).map S = m.map (S ∘ T) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hS hT]

theorem probability_map_id (m : ProbabilityMeasure X) : m.map id = m := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]

variable [TopologicalSpace X] [BorelSpace X]

theorem lawAverage_integral (m : ℕ → ProbabilityMeasure X) (n : ℕ)
    (f : BoundedContinuousFunction X ℝ) :
    (∫ x, f x ∂(lawAverage m n : Measure X)) =
      (∑ i ∈ Finset.range (n+1), (∫ x, f x ∂(m i : Measure X)))/(↑(n+1):ℝ) := by
  rw [lawAverage,ProbabilityMeasure.coe_mk,integral_smul_measure,
    integral_finsetSum_measure (fun i _ => f.integrable _),ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]

theorem lawAverage_shift_bound (m : ℕ → ProbabilityMeasure X) (n : ℕ)
    (f : BoundedContinuousFunction X ℝ) :
    |(∫ x, f x ∂(lawAverage (fun i => m (i+1)) n : Measure X))-
      (∫ x, f x ∂(lawAverage m n : Measure X))| ≤ (2*‖f‖)/(↑(n+1):ℝ) := by
  let a (i : ℕ) := ∫ x, f x ∂(m i : Measure X)
  have hb (i : ℕ) : |a i| ≤ ‖f‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := (m i : Measure X))
      (f := f) (C := ‖f‖) (ae_of_all _ f.norm_coe_le_norm)
    simpa [a,Measure.real,Real.norm_eq_abs] using h
  rw [lawAverage_integral,lawAverage_integral,← sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1)),← Finset.sum_sub_distrib,
    Finset.sum_range_sub a,two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb _) (hb _)))
    (Nat.cast_nonneg _)

theorem lawAverage_invariant [PolishSpace X] {m : ℕ → ProbabilityMeasure X} {T : X → X}
    (hT : Continuous T) (hm : ∀ n, (m n).map T = m (n+1))
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {π : ProbabilityMeasure X}
    (he : Tendsto (lawAverage m ∘ s) atTop (𝓝 π)) : π.map T = π := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ he hT
  apply tendsto_nhds_unique hmap
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp he f
  have ht : Tendsto (fun n => (↑(s n+1):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hs)
  have hz := (tendsto_const_nhds (x := 2*‖f‖)).div_atTop ht
  have hdiff : Tendsto (fun n =>
      (∫ x, f x ∂((lawAverage m (s n)).map T : Measure X))-
      (∫ x, f x ∂(lawAverage m (s n) : Measure X))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hz
    refine Eventually.of_forall fun n => ?_
    simp only [lawAverage_map _ _ hT.measurable,hm]
    exact lawAverage_shift_bound m (s n) f
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hdiff.add hlim

end Directions.BandGap.Lift
