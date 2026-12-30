/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalCollapse
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# A compatible metric and Borel structure on a one-point compactification

The metric is used only for compactness and uniform continuity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
namespace Directions.BandGap.Lift

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem pointSecondCountable (E : Type*) [NormedAddCommGroup E] [ProperSpace E] :
    SecondCountableTopology (OnePoint E) := by
  let C (n : ℕ) : Set (OnePoint E) := (OnePoint.some '' Metric.closedBall (0:E) n)ᶜ
  let B : Set (Set (OnePoint E)) := (fun s => OnePoint.some '' s) '' countableBasis E ∪ range C
  have hc : B.Countable :=
    ((countable_countableBasis E).image _).union (countable_range _)
  refine IsTopologicalBasis.secondCountableTopology ?_ hc
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ (⟨U,hU,rfl⟩|⟨n,rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis E).isOpen hU)
    exact (OnePoint.isClosed_image_coe.mpr
      ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩).isOpen_compl
  intro z U hz hU
  induction z using OnePoint.rec with
  | infty =>
    have hk := (OnePoint.isOpen_iff_of_mem hz).mp hU
    obtain ⟨r,hr⟩ := hk.2.isBounded.subset_closedBall 0
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨C n,Or.inr (mem_range_self _),OnePoint.infty_notMem_image_coe,?_⟩
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact hz
    | coe y =>
      by_contra h
      have hh := hr (show y ∈ (OnePoint.some ⁻¹' U)ᶜ from h)
      exact hy ⟨y,Metric.closedBall_subset_closedBall hn.le hh,rfl⟩
  | coe x =>
    obtain ⟨V,hV,hx,hsub⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open
      (show x ∈ OnePoint.some ⁻¹' U from hz) (hU.preimage OnePoint.continuous_coe)
    exact ⟨_,Or.inl ⟨V,hV,rfl⟩,⟨x,hx,rfl⟩,image_subset_iff.mpr hsub⟩

abbrev pointMetric (E : Type*) [NormedAddCommGroup E] [ProperSpace E] : MetricSpace (OnePoint E) := by
  letI := pointSecondCountable E
  exact metrizableSpaceMetric _

abbrev pointMeasurable (E : Type*) [TopologicalSpace E] : MeasurableSpace (OnePoint E) :=
  borel _

attribute [local instance] pointMeasurable

theorem pointBorel (E : Type*) [TopologicalSpace E] : BorelSpace (OnePoint E) := ⟨rfl⟩

attribute [local instance] pointBorel pointMetric

omit [ProperSpace E] in
theorem point_inclusion :
    Tendsto (OnePoint.some : E → OnePoint E) (cocompact E) (𝓝 OnePoint.infty) := by
  rw [← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

def unpoint {E : Type*} [Zero E] (z : OnePoint E) : E := z.elim 0 id

theorem unpoint_some {E : Type*} [Zero E] (x : E) :
    unpoint (OnePoint.some x) = x := rfl

theorem point_unpoint {E : Type*} [Zero E] {z : OnePoint E} (h : z ≠ OnePoint.infty) :
    OnePoint.some (unpoint z) = z := by
  obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
  rfl

variable [MeasurableSpace E] [BorelSpace E]

omit [ProperSpace E] in
theorem measurable_unpoint : Measurable (unpoint : OnePoint E → E) := by
  intro s hs
  have h := (OnePoint.isOpenEmbedding_coe (X := E)).measurableEmbedding.measurableSet_image' hs
  by_cases he : (0:E) ∈ s
  · have hu : unpoint ⁻¹' s = OnePoint.some '' s ∪ {OnePoint.infty} := by
      ext x
      induction x using OnePoint.rec <;> simp [unpoint,he]
    rw [hu]
    exact h.union (measurableSet_singleton _)
  have hu : unpoint ⁻¹' s = OnePoint.some '' s := by
    ext x
    induction x using OnePoint.rec <;> simp [unpoint,he]
  rwa [hu]

end Directions.BandGap.Lift
