module

public import Directions.Reduction.Trace27Cover
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Continuity sets and bounded nonnegative kernels under mask limits
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {α ι : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {B : MaskBasis α} {P : ι → Measure α} {μ : Measure α} {l : Filter ι}
    [∀ i, IsFiniteMeasure (P i)] [IsFiniteMeasure μ]

theorem MaskLimit.upper (hp : MaskLimit B P l μ) {U : Set α} (hu : IsClosed U)
    {c : ℝ} (hc : μ.real U < c) : ∀ᶠ i in l, (P i).real U < c := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have ht : μ.real univ - d < μ.real Uᶜ := by
    rw [measureReal_compl hu.measurableSet]
    linarith
  filter_upwards [hp.lower hu.isOpen_compl ht,(hp _ B.full).eventually
    (eventually_lt_nhds (show μ.real univ < μ.real univ + (c-d) by linarith))]
    with i he hf
  rw [measureReal_compl hu.measurableSet] at he
  linarith only [he,hf]

theorem MaskLimit.continuity_set (hp : MaskLimit B P l μ) {U : Set α}
    (hu : μ (frontier U) = 0) :
    Tendsto (fun i => (P i).real U) l (𝓝 (μ.real U)) := by
  have he : μ.real (closure U) = μ.real (interior U) := by
    have hz : μ.real (closure U \ interior U) = 0 := (measureReal_eq_zero_iff).mpr hu
    rw [measureReal_sdiff (interior_subset.trans subset_closure) isOpen_interior.measurableSet,
      sub_eq_zero] at hz
    exact hz
  have hl : μ.real (interior U) = μ.real U := by
    apply le_antisymm (measureReal_mono interior_subset)
    exact (measureReal_mono subset_closure).trans_eq he
  rw [tendsto_order]
  constructor
  · intro c hc
    filter_upwards [hp.lower isOpen_interior (hc.trans_eq hl.symm)] with i hi
    exact hi.trans_le (measureReal_mono interior_subset)
  · intro c hc
    filter_upwards [hp.upper isClosed_closure ((he.trans hl).trans_lt hc)] with i hi
    exact (measureReal_mono subset_closure).trans_lt hi

omit [TopologicalSpace α] [OpensMeasurableSpace α] in
theorem level_measurable (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Measurable (fun z : ℝ => μ.real {x | z < f x}) := by
  apply Antitone.measurable
  exact fun _ _ h => measureReal_mono fun _ hx => lt_of_le_of_lt h hx

omit [TopologicalSpace α] [OpensMeasurableSpace α] in
theorem bounded_integrable {f : α → ℝ} {M : ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M) :
    Integrable f μ := by
  refine (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ ?_)
  intro x
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hn x)] using hb x

theorem MaskLimit.levels [l.IsCountablyGenerated] (hp : MaskLimit B P l μ)
    {f : α → ℝ} {M : ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ M) (hc : ∀ z : ℝ, 0 < z → μ (frontier {x | z < f x}) = 0) :
    Tendsto (fun i => ∫ x, f x ∂P i) l (𝓝 (∫ x, f x ∂μ)) := by
  let C := μ.real univ + 1
  have he (η : Measure α) [IsFiniteMeasure η] :
      (∫ x, f x ∂η) = ∫ z in Ioi (0:ℝ),η.real {x | z < f x} :=
    (bounded_integrable hf hn hb).integral_eq_integral_meas_lt (ae_of_all _ hn)
  simp_rw [he]
  have hi : Integrable ((Ioc (0:ℝ) M).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by finiteness))
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.restrict ?_
  · exact Eventually.of_forall fun i => (level_measurable (P i) f).aestronglyMeasurable
  · filter_upwards [(hp _ B.full).eventually
      (eventually_le_nhds (show μ.real univ < C by unfold C; linarith))] with i h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    change 0 < z at hz
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    by_cases hu : z ≤ M
    · rw [indicator_of_mem (show z ∈ Ioc 0 M from ⟨hz,hu⟩)]
      exact (measureReal_mono (subset_univ _)).trans h
    · have heq : {x | z < f x} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hu ((lt_of_lt_of_le hx (hb x)).le)
      rw [heq,measureReal_empty,indicator_of_notMem (show z ∉ Ioc 0 M from fun h' => hu h'.2)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hp.continuity_set (hc z hz)

end Trace
end Directions
