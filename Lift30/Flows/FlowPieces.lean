/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.AxisLimit
public import Lift30.Ranks.RankDiagram

/-!
# Measure-preserving re-rootings assembled from countably many shifts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

variable [MeasurableSpace Ω] {μ : Measure Ω} {I : Type*} [Countable I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

theorem by_tag (μ : Measure Ω) {a : Ω → I} (ha : Measurable a)
    {s : Set Ω} (hs : MeasurableSet s) :
    μ s = ∑' i : I, μ (s ∩ a ⁻¹' {i}) := by
  have h : Pairwise (fun i j => Disjoint (s ∩ a ⁻¹' {i}) (s ∩ a ⁻¹' {j})) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hij ((show a x = i from hx.2).symm.trans (show a x = j from hy.2))
  rw [← measure_iUnion (f := fun i => s ∩ a ⁻¹' {i}) h
    (fun i => hs.inter (ha (measurableSet_singleton i)))]
  congr 1
  ext x
  simp [← Set.inter_iUnion]

theorem measurable_switch {Y : Type*} [MeasurableSpace Y] {a : Ω → I}
    (ha : Measurable a) {F : I → Ω → Y} (hF : ∀ i, Measurable (F i)) :
    Measurable (fun x => F (a x) x) :=
  (measurable_from_prod_countable_right (f := uncurry F) hF).comp
    (ha.prodMk measurable_id)

/-- A bijection formed by taking a different invertible shift at each state
preserves a common invariant measure. -/
theorem preserves_switch {a : Ω → I} (ha : Measurable a) {F : I → Ω → Ω}
    (hF : ∀ i, MeasurePreserving (F i) μ μ) (hi : ∀ i, Injective (F i))
    {f g : Ω → Ω} (he : ∀ x, f x = F (a x) x) (hg : Measurable g)
    (hl : LeftInverse g f) (hr : LeftInverse f g) : MeasurePreserving f μ μ := by
  have hf : Measurable f := by
    rw [funext he]
    exact measurable_switch ha fun i => (hF i).measurable
  refine ⟨hf, ?_⟩
  ext s hs
  rw [Measure.map_apply hf hs, by_tag μ ha (hf hs), by_tag μ (ha.comp hg) hs]
  apply tsum_congr
  intro i
  have hac := hs.inter ((ha.comp hg) (measurableSet_singleton i))
  rw [← (hF i).measure_preimage hac.nullMeasurableSet]
  congr 1
  ext x
  change (f x ∈ s ∧ a x = i) ↔ F i x ∈ s ∧ a (g (F i x)) = i
  constructor
  · rintro ⟨hx,rfl⟩
    rw [← he, hl x]
    exact ⟨hx,rfl⟩
  rintro ⟨hx,ha'⟩
  have he' := he (g (F i x))
  rw [hr _, ha'] at he'
  rw [hi i he'.symm] at ha'
  rw [he, ha']
  exact ⟨hx,rfl⟩

omit [MeasurableSpace Ω] in
theorem axis_injective (U : Axis Ω) (i : ℤ) : Injective (U.move i) := by
  apply LeftInverse.injective (g := U.move (-i))
  intro x
  rw [← U.add, neg_add_cancel, U.zero]

end Directions.BandGap.Lift.Rank
