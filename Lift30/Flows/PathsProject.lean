/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PathsEncode

/-!
# Forgetting marks, preserving the base sample and its almost sure properties
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
namespace Paths

variable {K L : Type*}

def project (p : K → L) (x : World K) : World L := (x.1, fun w => p (x.2 w))

@[simp] theorem project_shift (p : K → L) (w : Tail.Window) (x : World K) :
    project p (shift w x) = shift w (project p x) := rfl

@[simp] theorem project_rank (p : K → L) (x : World K) (j i : ℤ) :
    (flow L).rank (project p x) j i = (flow K).rank x j i := rfl

theorem continuous_project [TopologicalSpace K] [TopologicalSpace L] {p : K → L}
    (hp : Continuous p) : Continuous (project p) :=
  continuous_fst.prodMk (continuous_pi fun w => hp.comp (continuous_mark w))

theorem measurable_project [MeasurableSpace K] [MeasurableSpace L] {p : K → L}
    (hp : Measurable p) : Measurable (project p) :=
  measurable_fst.prodMk (Measurable.of_eval fun w => hp.comp
    ((measurable_pi_apply w).comp measurable_snd))

theorem project_encode {f : World K → L} {p : L → K}
    (h : ∀ x, p (f x) = x.2 0) :
    LeftInverse (project p) (encode (flow K) f) := by
  intro x
  apply Prod.ext
  · apply Subtype.ext
    funext w j
    apply Subtype.ext
    change (flow K).rank ((flow K).root x w.1 w.2) j 0 = disp x.1.1 w j
    rw [root_eq, show (w.1,w.2) = w from rfl]
    change 0 + disp x.1.1 (w + (0,0)) j = _
    rw [show ((0,0) : Tail.Window) = 0 from rfl,add_zero,zero_add]
  · funext w
    change p (f ((flow K).root x w.1 w.2)) = _
    rw [h, root_eq]
    change x.2 (w + 0) = x.2 w
    rw [add_zero]

theorem ae_image {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} {f : X → Y} {p : Y → X}
    (hf : Measurable f) (hp : Measurable p) (h : LeftInverse p f)
    {Q : Y → Prop} (hQ : ∀ᵐ x ∂μ, Q (f x)) :
    ∀ᵐ y ∂μ.map f, Q y := by
  have he : ∀ᵐ y ∂μ.map f, f (p y) = y := by
    apply (ae_map_iff hf.aemeasurable (measurableSet_eq_fun (hf.comp hp) measurable_id)).mpr
    exact Eventually.of_forall fun x => congrArg f (h x)
  have hm : MeasurePreserving p (μ.map f) μ := by
    refine ⟨hp, ?_⟩
    rw [Measure.map_map hp hf, h.id, Measure.map_id]
  filter_upwards [he, hm.quasiMeasurePreserving.ae hQ] with y hy hz
  rwa [← hy]

theorem ae_recover {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} {f : X → Y} {p : Y → X} {ν : X → ProbabilityMeasure Y}
    (hf : Measurable f) (hp : Measurable p) (h : LeftInverse p f) (hm : Measurable ν)
    (he : μ.bind (fun x => (ν x : Measure Y)) = μ.map f)
    {Q : Y → Prop} (hQ : ∀ᵐ x ∂μ, Q (f x)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(ν x : Measure Y), Q y := by
  have hv : Measurable (fun x => (ν x : Measure Y)) := measurable_subtypeVal.comp hm
  have ha := ae_image hf hp h hQ
  rw [← he] at ha
  exact Measure.ae_ae_of_ae_bind hv.aemeasurable ha

end Paths

end Directions.BandGap.Lift.Rank
