/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowPieces
public import Lift30.Flows.LawShift

/-!
# Following a particle through reversals of arbitrary finite length
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {Ω : Type*}

/-- A change of the time and spatial origins reindexes all particles. -/
structure Flow (Ω : Type*) where
  time : Axis Ω
  space : Axis Ω
  comm : time.Commutes space
  rank : Ω → ℤ → ℤ → ℤ
  initial : ∀ ω i, rank ω 0 i = i
  bij : ∀ ω j, Bijective (rank ω j)
  spatial : ∀ ω k j i, rank (space.move k ω) j i = rank ω j (i+k) - k
  temporal : ∀ ω k j i, rank (time.move k ω) j (rank ω k i) = rank ω (k+j) i

namespace Flow

variable (P : Flow Ω)

def root (ω : Ω) (j k : ℤ) : Ω := P.space.move k (P.time.move j ω)

theorem rank_root (ω : Ω) (t a j i : ℤ) :
    P.rank (P.root ω t a) j (P.rank ω t i - a) = P.rank ω (t+j) i - a := by
  rw [root, P.spatial, sub_add_cancel, P.temporal]

theorem root_root (ω : Ω) (t a j k : ℤ) :
    P.root (P.root ω t a) j k = P.root ω (t+j) (a+k) := by
  unfold root
  rw [P.comm j a, ← P.space.add, ← P.time.add, add_comm k, add_comm j]

/-- The group action that moves with the particle currently at the origin. -/
def follow : Axis Ω where
  move t ω := P.root ω t (P.rank ω t 0)
  zero ω := by rw [root, P.initial, P.time.zero, P.space.zero]
  add i j ω := by
    have h := P.rank_root ω j (P.rank ω j 0) i 0
    rw [sub_self] at h
    rw [P.root_root, h, add_sub_cancel, add_comm i j]

theorem rank_follow (ω : Ω) (t j : ℤ) :
    P.rank (P.follow.move t ω) j 0 = P.rank ω (t+j) 0 - P.rank ω t 0 := by
  simpa only [follow, sub_self] using P.rank_root ω t (P.rank ω t 0) j 0

variable [MeasurableSpace Ω] {μ : Measure Ω}

structure Stationary (μ : Measure Ω) : Prop where
  time : P.time.Preserves μ
  space : P.space.Preserves μ
  ranks : ∀ j i, Measurable (fun ω => P.rank ω j i)

namespace Stationary

variable {P}

theorem root (h : P.Stationary μ) (j k : ℤ) :
    MeasurePreserving (fun ω => P.root ω j k) μ μ :=
  (h.space k).comp (h.time j)

theorem follow_measurable (h : P.Stationary μ) (j : ℤ) : Measurable (P.follow.move j) :=
  measurable_switch (h.ranks j 0) (F := fun k ω => P.root ω j k) fun i => (h.root j i).measurable

theorem follow (h : P.Stationary μ) : P.follow.Preserves μ := by
  intro j
  apply preserves_switch (f := P.follow.move j) (h.ranks j 0) (fun k => h.root j k)
    (fun k => (axis_injective P.space k).comp (axis_injective P.time j))
    (fun _ => rfl) (h.follow_measurable (-j))
  · intro x
    rw [← P.follow.add, neg_add_cancel, P.follow.zero]
  · intro x
    rw [← P.follow.add, add_neg_cancel, P.follow.zero]

end Stationary
end Flow

end Directions.BandGap.Lift.Rank.Wild
