module

public import Directions.Reduction.Trace27CloudBoundary

/-!
# Weak convergence of translated clouds and product frequencies
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap
open scoped Topology Classical

variable {P : ℕ → Finset ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {o : ℂ} {ρ : Measure (ℝ × ℝ)} {U : Set (ℝ × ℝ)}

def sampleLaw (o : ℂ) (hp : ∀ i, (P i).Nonempty) (i : ℕ) : Measure (ℝ × ℝ) :=
  empiricalLaw o (hp i)

instance probability_sample (o : ℂ) (hp : ∀ i, (P i).Nonempty) (i : ℕ) :
    IsProbabilityMeasure (sampleLaw o hp i) := by unfold sampleLaw; infer_instance

theorem weak_centered (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty) (o : ℂ) :
    Tendsto (fun i => empiricalLaw o (hp i)) atTop
      (𝓝 (⟨centered μ o,inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have hf : Continuous (fun p => f (axis o p)) := f.continuous.comp (axis_continuous o)
  change Tendsto (fun i => ∫ z,f z ∂(empiricalLaw o (hp i) : Measure (ℝ × ℝ)))
    atTop (𝓝 (∫ z,f z ∂centered μ o))
  rw [centered,integral_map (axis_continuous o).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  simp_rw [empirical_integral]
  exact hl _ hf

theorem continuity_sample (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hu : centered μ o (frontier U) = 0) :
    Tendsto (fun i => (sampleLaw o hp i).real U) atTop (𝓝 ((centered μ o).real U)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (weak_centered hl hp o) (E := U) hu
  exact (ENNReal.tendsto_toReal (measure_lt_top _ _).ne).comp ht

theorem mask_sample (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : NoLines (centered μ o)) :
    MaskLimit planeMasks (sampleLaw o hp) atTop (centered μ o) := by
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  exact continuity_sample hl hp (hn.rectangle hx hy)

theorem sample_bands (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : NoLines (centered μ o)) : BandLimit P o (centered μ o) := by
  intro s b r _ X hx
  apply (continuity_sample hl hp (hn.band hx s b r)).congr'
  exact Eventually.of_forall fun i => empirical_mass o (hp i) (band_measurable hx.meas)

theorem internal_eq (P : Finset ℂ) (o : ℂ) (s b r w : ℝ) (X : Set ℝ) :
    internal (team P o s b r X) o s w =
      pairPicked P o ((band s b r X ×ˢ band s b r X) ∩ stripDirections s w) := by
  ext e
  simp only [internal,team,picked,pairPicked,Finset.mem_filter,Finset.mem_product,
    mem_inter_iff,mem_prod]
  tauto

theorem sample_internal (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : NoLines (centered μ o)) : InternalUpper P o (centered μ o) := by
  intro s b r w _ _ X hx c hc
  let V := (band s b r X ×ˢ band s b r X) ∩ stripDirections s w
  have hm : MeasurableSet V := ((band_measurable hx.meas).prod
    (band_measurable hx.meas)).inter (stripDirections_measurable _ _)
  have hi : ((centered μ o).prod (centered μ o)).real (closure V) < c :=
    (closure_internal (hn.band hx s b r) s w).trans_lt hc
  have ht := mask_sample hl hp hn
  filter_upwards [(ht.prod ht).upper isClosed_closure hi] with i he
  rw [internal_eq,← empirical_pair o (hp i) hm]
  exact (measureReal_mono subset_closure).trans_lt he

end SampleScreen

end Trace
end Directions
