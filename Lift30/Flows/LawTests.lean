/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.AveragePoint
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-!
# Countable tests for weak convergence and measurability
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
theorem test_bound (g : C(K, ℝ)) (x : K) : |g x| ≤ ‖g‖ :=
  (Real.norm_eq_abs _).symm.le.trans (g.norm_coe_le_norm x)

theorem test_integrable {ν : Measure K} [IsFiniteMeasure ν] (g : C(K, ℝ)) :
    Integrable g ν :=
  integrable_of_bound g.continuous.measurable (test_bound g)

theorem test_continuous (ν : ProbabilityMeasure K) :
    Continuous (fun g : C(K, ℝ) => ∫ x, g x ∂(ν : Measure K)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro g h
  rw [dist_eq_norm, ← integral_sub (test_integrable g) (test_integrable h),
    dist_eq_norm]
  have hb := norm_integral_le_of_norm_le_const (μ := (ν : Measure K))
    (f := fun x => g x - h x) (C := ‖g - h‖)
    (Eventually.of_forall fun x => (g - h).norm_coe_le_norm x)
  simpa using hb

def moments (ν : ProbabilityMeasure K) (j : ℕ) : ℝ :=
  ∫ x, denseSeq C(K, ℝ) j x ∂(ν : Measure K)

theorem moments_embedding : IsClosedEmbedding (moments (K := K)) := by
  have h : Continuous (moments (K := K)) :=
    continuous_pi fun j => ProbabilityMeasure.continuous_integral_of_compactSpace
      (denseSeq C(K, ℝ) j)
  apply h.isClosedEmbedding
  intro ν η he
  have h' := (denseRange_denseSeq C(K, ℝ)).equalizer
    (test_continuous ν) (test_continuous η) he
  exact ProbabilityMeasure.toMeasure_injective <|
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => congrFun h' g.toContinuousMap

omit [CompactSpace K] in
theorem measurable_law {Ω : Type*} [MeasurableSpace Ω] {ν : Ω → ProbabilityMeasure K}
    (h : ∀ g : C(K, ℝ), Measurable (fun ω => ∫ x, g x ∂(ν ω : Measure K))) :
    Measurable ν := by
  have hm : Measurable (fun ω => (ν ω : Measure K)) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    intro s hs
    let g : ℕ → C(K, ℝ) := fun n =>
      ⟨fun x => thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) s x, by fun_prop⟩
    have ht : Measurable (fun ω => (ν ω : Measure K).real s) := by
      refine measurable_of_tendsto_metrizable (fun n => h (g n)) (tendsto_pi_nhds.mpr ?_)
      exact fun ω => tendsto_integral_thickenedIndicator_of_isClosed (ν ω : Measure K) hs
        (δs := fun n => 1 / (n + 1 : ℝ)) (fun _ => by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have he : ∀ ω, ENNReal.ofReal ((ν ω : Measure K).real s) = (ν ω : Measure K) s :=
      fun _ => ofReal_measureReal (measure_ne_top _ _)
    simpa only [he] using ht.ennreal_ofReal
  exact hm.subtype_mk

end Directions.BandGap.Lift.Average
