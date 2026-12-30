/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingRows
public import Lift30.Ranks.ScorePaths

/-!
# Recording velocity and activity continuously while retaining the original state
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Drawing

open Paths
open _root_.Lift30.Second (Readout)

variable {B : ℝ}

abbrev Decor (B : ℝ) := Set.Icc (-1:ℝ) 1 × Set.Icc (0:ℝ) 1 × Sensor B
abbrev Decorated (B : ℝ) := World (Decor B)

instance metric_decor : MetricSpace (Decor B) := TopologicalSpace.metrizableSpaceMetric _
instance borel_decor : BorelSpace (Decor B) := by infer_instance
instance inhabited_decor : Nonempty (Decor B) :=
  ⟨⟨0,by simp⟩,⟨0,by simp⟩,false,⟨0,by simp⟩,fun _ => ⟨0,by simp⟩⟩

def readout (B : ℝ) : Readout (Decor B) where
  velocity w i := (w.2 (0,i)).1
  activity w j := (w.2 (j,0)).2.1
  vel_cont i := continuous_subtypeVal.comp (continuous_mark (0,i)).fst
  act_cont j := continuous_subtypeVal.comp (continuous_mark (j,0)).snd.fst

def busy (x : State B) (j : ℤ) := ∃ i l, (system B).Swap x j i l

def decor (B : ℝ) (x : State B) : Decor B :=
  (⟨-(system B).speed x 0,by rw [Set.mem_Icc,← abs_le,abs_neg];exact (system B).speed_bound _ _⟩,
    if busy x 0 then ⟨1,by simp⟩ else ⟨0,by simp⟩,x.2 0)

def decorate : State B → Decorated B := encode (system B) (decor B)

def restore : Decorated B → State B := project (fun z : Decor B => z.2.2)

theorem restore_decorate : LeftInverse (restore (B:=B)) decorate :=
  project_encode (fun _ => rfl)

theorem restore_shift (w : Tail.Window) (y : Decorated B) :
    restore (shift w y) = shift w (restore y) := rfl

theorem measurable_restore : Measurable (restore (B:=B)) :=
  measurable_project measurable_snd.snd

theorem decorate_root (x : State B) (j i : ℤ) :
    decorate ((system B).root x j i) = shift (j,i) (decorate x) :=
  encode_root _ _ _ _ _

theorem rank_decorate (x : State B) (j i : ℤ) :
    (flow (Decor B)).rank (decorate x) j i = (system B).rank x j i :=
  rank_encode _ _ _ _ _

theorem swap_decorate (x : State B) (j i l : ℤ) :
    (flow (Decor B)).Swap (decorate x) j i l ↔ (system B).Swap x j i l := by
  simp only [Flow.Swap,Flip,rank_decorate]

theorem velocity_decorate (x : State B) (i : ℤ) :
    (readout B).velocity (decorate x) i = -(system B).speed x i := by
  change -(system B).speed ((system B).root x 0 i) 0 = _
  simpa only [Flow.initial,sub_self] using congrArg Neg.neg ((system B).speed_root x 0 i i)

theorem busy_root (x : State B) (t a j : ℤ) :
    busy ((system B).root x t a) j ↔ busy x (t+j) := by
  have hs : Surjective (fun i => (system B).rank x t i - a) :=
    (Equiv.subRight a).surjective.comp ((system B).bij x t).surjective
  constructor
  · rintro ⟨i,k,h⟩
    obtain ⟨l,rfl⟩ := hs i
    obtain ⟨r,rfl⟩ := hs k
    exact ⟨l,r,((system B).swap_root x t a j l r).mp h⟩
  rintro ⟨i,k,h⟩
  exact ⟨_,_,((system B).swap_root x t a j i k).mpr h⟩

theorem activity_decorate (x : State B) (j : ℤ) :
    (readout B).activity (decorate x) j = if busy x j then 1 else 0 := by
  change ((if busy ((system B).root x j 0) 0 then ⟨1,by simp⟩ else
    ⟨0,by simp⟩ : Set.Icc (0:ℝ) 1) : ℝ) = _
  rw [busy_root,add_zero]
  split <;> rfl

variable {μ : Measure (State B)}

theorem measurable_decor (h : (system B).Stationary μ) : Measurable (decor B) := by
  have hs : MeasurableSet {x : State B | busy x 0} := by
    unfold busy
    rw [Set.ofPred_exists]
    refine .iUnion fun i => ?_
    rw [Set.ofPred_exists]
    exact .iUnion fun l => h.measurable_swap _ _ _
  exact (h.measurable_speed 0).neg.subtype_mk.prodMk
    ((Measurable.ite hs measurable_const measurable_const).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))

theorem measurable_decorate (h : (system B).Stationary μ) : Measurable (decorate (B:=B)) :=
  measurable_encode h (measurable_decor h)

end Directions.BandGap.Lift.Rank.Drawing

