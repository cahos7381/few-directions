/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PathsProject

/-!
# From a deterministic rank array to an orbit of the compact system
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

open Tail

structure Board where
  rank : ℤ → ℤ → ℤ
  initial : ∀ i, rank 0 i = i
  bij : ∀ j, Bijective (rank j)
  step : ∀ j i, |rank (j+1) i - rank j i| ≤ 1

namespace Board

variable (B : Board)

def tag (w : Window) (i : ℤ) : ℤ := invFun (B.rank w.1) (i+w.2)

theorem rank_tag (w : Window) (i : ℤ) : B.rank w.1 (B.tag w i) = i + w.2 :=
  Function.invFun_eq ((B.bij w.1).2 (i+w.2))

theorem tag_rank (t k i : ℤ) : B.tag (t,k) (B.rank t i - k) = i := by
  apply (B.bij t).1
  simpa only [sub_add_cancel] using B.rank_tag (t,k) (B.rank t i - k)

theorem tag_bij (w : Window) : Bijective (B.tag w) := by
  constructor
  · intro i k he
    exact add_right_cancel (show i + w.2 = k + w.2 by rw [← B.rank_tag, ← B.rank_tag, he])
  exact fun i => ⟨B.rank w.1 i-w.2,B.tag_rank _ _ i⟩

def relative (w : Window) (j i : ℤ) : ℤ := B.rank (w.1+j) (B.tag w i) - w.2

def time : Axis Window where
  move t w := (w.1+t,w.2)
  zero w := by simp
  add i j w := by simp [add_assoc, add_comm i j]

def space : Axis Window where
  move a w := (w.1,w.2+a)
  zero w := by simp
  add i j w := by simp [add_assoc, add_comm i j]

def action : Flow Window where
  time := time
  space := space
  comm _ _ _ := rfl
  rank := B.relative
  initial w i := by rw [relative, add_zero, rank_tag, add_sub_cancel_right]
  local_step w i := by
    rw [relative, show B.rank (w.1+1) (B.tag w i) - w.2 - i =
      B.rank (w.1+1) (B.tag w i) - B.rank w.1 (B.tag w i) by rw [rank_tag]; omega]
    exact B.step _ _
  bij w j := ((Equiv.subRight w.2).bijective.comp (B.bij (w.1+j))).comp (B.tag_bij w)
  spatial w k j i := by
    change B.rank (w.1+j) (B.tag (w.1,w.2+k) i) - (w.2+k) = _
    have he : B.tag (w.1,w.2+k) i = B.tag w (i+k) := by
      unfold tag
      simp [add_comm,add_left_comm]
    rw [he, relative]
    omega
  temporal w k j i := by
    change B.rank (w.1+k+j) (B.tag (w.1+k,w.2) (B.rank (w.1+k) (B.tag w i)-w.2)) - w.2 = _
    rw [tag_rank, add_assoc, relative]

theorem rank_eq (w : Window) (t i : ℤ) :
    B.action.rank w t i = B.rank (w.1+t) (B.tag w i) - w.2 := rfl

theorem root_eq (w : Window) (t k : ℤ) : B.action.root w t k = w + (t,k) := rfl

theorem swap_eq (w : Window) (t i k : ℤ) :
    B.action.Swap w t i k ↔ Flip (B.rank (w.1+t)) (B.rank (w.1+t+1)) (B.tag w i) (B.tag w k) := by
  simp only [Flow.Swap, Flip, B.rank_eq, add_assoc, sub_lt_sub_iff_right]

theorem same_tag (w : Window) (t i : ℤ) :
    B.tag (w + (t,B.action.rank w t i)) 0 = B.tag w i := by
  rw [rank_eq]
  change B.tag (w.1+t,w.2 + (B.rank (w.1+t) (B.tag w i) - w.2)) 0 = _
  rw [add_sub_cancel]
  apply (B.bij (w.1+t)).1
  simpa using B.rank_tag (w.1+t,B.rank (w.1+t) (B.tag w i)) 0

def scene {K : Type*} (mark : Window → K) (w : Window) : Paths.World K :=
  Paths.encode B.action mark w

theorem scene_rank {K : Type*} (mark : Window → K) (w : Window) (j i : ℤ) :
    (Paths.flow K).rank (B.scene mark w) j i = B.rank (w.1+j) (B.tag w i) - w.2 :=
  Paths.rank_encode B.action mark w j i

theorem scene_shift {K : Type*} (mark : Window → K) (w a : Window) :
    B.scene mark (w+a) = Paths.shift a (B.scene mark w) :=
  Paths.encode_root B.action mark w a.1 a.2

end Board

end Directions.BandGap.Lift.Rank
