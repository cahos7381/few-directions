/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.StepPaired
public import Lift30.Flows.PathsEncode
public import Lift30.Flows.DrawingFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*} {P : Flow Ω} {x : Ω}

theorem UnitSteps.root (h : P.UnitSteps x) (t k : ℤ) : P.UnitSteps (P.root x t k) := by
  intro j i
  obtain ⟨a,ha⟩ := (P.bij x t).2 (i+k)
  have he : P.rank x t a - k = i := by omega
  rw [←he,P.rank_root,P.rank_root,sub_sub_sub_cancel_right,←add_assoc]
  exact h _ _

theorem unitSteps_root (P : Flow Ω) (x : Ω) (t k : ℤ) :
    P.UnitSteps (P.root x t k) ↔ P.UnitSteps x := by
  refine ⟨fun h => ?_, fun h => h.root t k⟩
  have hh := h.root (-t) (-k)
  rw [P.root_root,add_neg_cancel,add_neg_cancel,Flow.root,P.time.zero,P.space.zero] at hh
  exact hh

/-- A globally defined bounded flow, agreeing with the Wild flow on its invariant
unit-step part. Exceptional samples use the constant paths. -/
def bounded (P : Flow Ω) : Rank.Flow Ω where
  time := P.time
  space := P.space
  comm := P.comm
  rank x j i := if P.UnitSteps x then P.rank x j i else i
  initial x i := by simp [P.initial]
  local_step x i := by
    by_cases h : P.UnitSteps x
    · simpa [h,P.initial] using h 0 i
    simp [h]
  bij x j := by
    by_cases h : P.UnitSteps x
    · simp only [h,ite_true]
      exact P.bij x j
    simp only [h,ite_false]
    exact bijective_id
  spatial x k j i := by
    have he : P.UnitSteps (P.space.move k x) ↔ P.UnitSteps x := by
      simpa only [Flow.root,P.time.zero] using P.unitSteps_root x 0 k
    simp only [he,P.spatial]
    split <;> omega
  temporal x k j i := by
    have he : P.UnitSteps (P.time.move k x) ↔ P.UnitSteps x := by
      simpa only [Flow.root,P.space.zero] using P.unitSteps_root x k 0
    simp only [he]
    split
    · exact P.temporal _ _ _ _
    rfl

theorem UnitSteps.rank (h : P.UnitSteps x) : P.bounded.rank x = P.rank x := by
  funext j i
  exact ite_eq_left h

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.measurable_steps (h : P.Stationary μ) :
    MeasurableSet {x | P.UnitSteps x} := by
  simp only [UnitSteps,Set.ofPred_forall]
  refine .iInter fun j => .iInter fun i => ?_
  exact ((h.ranks (j+1) i).sub (h.ranks j i)) (Set.to_countable {z : ℤ | |z| ≤ 1}).measurableSet

theorem Stationary.bounded (h : P.Stationary μ) : P.bounded.Stationary μ :=
  ⟨h.time,h.space,fun j i => Measurable.ite h.measurable_steps (h.ranks j i) measurable_const⟩

end Flow

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

def encode : State B → Rank.Drawing.State B :=
  Rank.Paths.encode (system B).bounded (fun x => x.2 0)

theorem encode_root (x : State B) (t k : ℤ) :
    encode ((system B).root x t k) = (Rank.Drawing.system B).root (encode x) t k := by
  rw [Rank.Paths.root_eq]
  exact Rank.Paths.encode_root (system B).bounded _ _ _ _

theorem encode_marks (x : State B) : (encode x).2 = x.2 := by
  funext w
  change ((system B).root x w.1 w.2).2 0 = _
  rw [Paths.root_eq]
  change x.2 (w+0) = x.2 w
  rw [add_zero]

theorem encode_rank (h : (system B).UnitSteps x) :
    (Rank.Drawing.system B).rank (encode x) = (system B).rank x := by
  funext j i
  rw [encode,Rank.Paths.rank_encode,h.rank]

theorem encode_measurable (h : (system B).Stationary μ) :
    Measurable (encode (B:=B)) :=
  Rank.Paths.measurable_encode h.bounded ((measurable_pi_apply 0).comp measurable_snd)

theorem encode_stationary (h : (system B).Stationary μ) :
    (Rank.Drawing.system B).Stationary (μ.map encode) := by
  have he := encode_measurable h
  suffices h' : ∀ w : Tail.Window, MeasurePreserving (Rank.Paths.shift w)
      (μ.map encode) (μ.map encode) from
    ⟨fun j => h' (j,0),fun i => h' (0,i),fun j i => (Rank.Paths.continuous_rank j i).measurable⟩
  rintro ⟨t,k⟩
  have hm := (Rank.Paths.continuous_shift (K:=Sensor B) (t,k)).measurable
  refine ⟨hm,?_⟩
  have hf : Rank.Paths.shift (t,k) ∘ encode (B:=B) =
      encode ∘ (fun x => (system B).root x t k) := by
    funext x
    rw [comp_apply,comp_apply,encode_root,Rank.Paths.root_eq]
  rw [Measure.map_map hm he,hf,←Measure.map_map he (h.root t k).measurable,(h.root t k).map_eq]

end Drawing
end Directions.BandGap.Lift.Rank.Wild
