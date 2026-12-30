/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowDistinct
public import Lift30.Flows.LawSupport

/-!
# Compact arrays of all integer particle displacements
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
namespace Paths

abbrev Slot (j : ℤ) := ↥(Icc (-|j|) |j| : Finset ℤ)
abbrev Record := Tail.Window → (j : ℤ) → Slot j

def disp (b : Record) (w : Tail.Window) (j : ℤ) : ℤ := b w j

theorem bound (b : Record) (w : Tail.Window) (j : ℤ) : |disp b w j| ≤ |j| :=
  abs_le.mpr (mem_Icc.mp (b w j).property)

@[simp] theorem disp_zero (b : Record) (w : Tail.Window) : disp b w 0 = 0 := by
  simpa using bound b w 0

theorem continuous_disp (w : Tail.Window) (j : ℤ) :
    Continuous fun b => disp b w j :=
  continuous_subtypeVal.comp ((continuous_apply j).comp (continuous_apply w))

theorem continuous_read {X I Y : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [DiscreteTopology I] [TopologicalSpace Y] {g : X → I} {f : I → X → Y}
    (hg : Continuous g) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => f (g x) x) :=
  ((continuous_prod_of_discrete_left (f := uncurry f)).mpr hf).comp
    (hg.prodMk continuous_id)

def Valid (b : Record) : Prop :=
  ∀ w t j, disp b w (t+j) = disp b w t + disp b (w + (t, disp b w t)) j

theorem closed_valid : IsClosed {b | Valid b} := by
  simp only [Valid, Set.ofPred_forall]
  refine isClosed_iInter fun w => isClosed_iInter fun t => isClosed_iInter fun j =>
    isClosed_eq (continuous_disp w (t+j)) ((continuous_disp w t).add ?_)
  exact continuous_read (f := fun i b => disp b (w + (t,i)) j)
    (continuous_disp w t) fun _ => continuous_disp _ _

abbrev Tracks := {b : Record // Valid b}

instance compact_tracks : CompactSpace Tracks :=
  isCompact_iff_compactSpace.mp closed_valid.isCompact

instance metric_tracks : MetricSpace Tracks :=
  let _ := (IsEmbedding.subtypeVal (p := Valid)).metrizableSpace
  TopologicalSpace.metrizableSpaceMetric Tracks

instance second_tracks : SecondCountableTopology Tracks :=
  (IsEmbedding.subtypeVal (p := Valid)).secondCountableTopology

instance borel_tracks : BorelSpace Tracks := by infer_instance

/-- All extra marks are local coordinates, with the same two translations. -/
abbrev World (K : Type*) := Tracks × (Tail.Window → K)

variable {K : Type*}

def translate (a : Tail.Window) (b : Tracks) : Tracks :=
  ⟨fun w => b.1 (a+w), by
    intro w t j
    change disp b.1 (a+w) (t+j) =
      disp b.1 (a+w) t + disp b.1 (a+(w+(t,disp b.1 (a+w) t))) j
    rw [← add_assoc, b.2]⟩

theorem continuous_translate (a : Tail.Window) :
    Continuous (translate a) := by
  have h : Continuous (fun b : Tracks => (fun w => b.1 (a+w) : Record)) :=
    continuous_pi fun w => (continuous_apply (a+w)).comp continuous_subtypeVal
  exact h.subtype_mk _

def shift (a : Tail.Window) (x : World K) : World K :=
  (translate a x.1, fun w => x.2 (a+w))

@[simp] theorem shift_zero (x : World K) : shift 0 x = x := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    exact congrArg x.1.1 (zero_add w)
  · funext w
    exact congrArg x.2 (zero_add w)

theorem shift_shift (a b : Tail.Window) (x : World K) :
    shift a (shift b x) = shift (a+b) x := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    exact congrArg x.1.1 (show b+(a+w)=a+b+w by rw [← add_assoc, add_comm a b])
  · funext w
    exact congrArg x.2 (show b+(a+w)=a+b+w by rw [← add_assoc, add_comm a b])

theorem continuous_shift [TopologicalSpace K] (a : Tail.Window) :
    Continuous (shift (K := K) a) :=
  ((continuous_translate a).comp continuous_fst).prodMk (continuous_pi fun w =>
    (continuous_apply (a+w)).comp continuous_snd)

end Paths

end Directions.BandGap.Lift.Rank
