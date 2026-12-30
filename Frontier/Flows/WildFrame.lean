/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildBoard
public import Frontier.Flows.WildBox

/-!
# Recording a physical sweep with arbitrary finite line multiplicities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average Wild.Paths
namespace Drawing

open Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
variable {B : ℝ}

abbrev Sensor (B : ℝ) :=
  Bool × Set.Icc (-|B|) |B| × (ℤ → Set.Icc (0:ℝ) 1)

abbrev State (B : ℝ) := World (Sensor B)

abbrev system (B : ℝ) := flow (Sensor B)

def flag (x : State B) (w : Tail.Window) : Bool := (x.2 w).1
def horiz (x : State B) (i : ℤ) : ℝ := (x.2 (0,i)).2.1
def clockData (x : State B) (e h : ℤ) : ℝ := (x.2 (e,0)).2.2 (h-e)

theorem continuous_flag (w : Tail.Window) : Continuous (fun x : State B => flag x w) :=
  (continuous_mark w).fst

theorem continuous_horiz (i : ℤ) : Continuous (fun x : State B => horiz x i) :=
  continuous_subtypeVal.comp (continuous_mark (0,i)).snd.fst

theorem continuous_clock (e h : ℤ) : Continuous (fun x : State B => clockData x e h) :=
  continuous_subtypeVal.comp ((continuous_apply (h-e)).comp (continuous_mark (e,0)).snd.snd)

structure Sheet (B : ℝ) where
  points : Finset ℂ
  regular : Projection.Clean points
  bound : ∀ z ∈ points, ‖z‖ ≤ B

namespace Sheet

variable (S : Sheet B)

def board : Board where
  rank := Projection.Raw.rank S.points
  initial := Projection.Raw.initial S.regular
  bij := rank_bij S.regular

def pointAt (w : Tail.Window) (i : ℤ) : ℂ := point S.points (S.board.tag w i)
def atTime (w : Tail.Window) (j : ℤ) : ℝ := time S.points (w.1+j)
def gap (j : ℤ) : ℝ := time S.points (j+1) - time S.points j

def sensor (w : Tail.Window) : Sensor B :=
  (decide (w ∈ box S.points),
    Set.projIcc _ _ (neg_le_self (abs_nonneg B)) (S.pointAt w 0).re,
    fun j => Set.projIcc _ _ zero_le_one (S.gap w.1 / (S.gap w.1 + S.gap (w.1+j))))

def state (w : Tail.Window) : State B := S.board.scene S.sensor w

theorem valid_state (w : Tail.Window) : Valid (S.state w).1 := trajectory_valid _ _

theorem mark (w a : Tail.Window) : (S.state w).2 a = S.sensor (w+a) := rfl

theorem state_shift (w a : Tail.Window) : S.state (w+a) = shift a (S.state w) :=
  S.board.scene_shift _ _ _

theorem state_root (w : Tail.Window) (t a : ℤ) :
    (system B).root (S.state w) t a = S.state (w+(t,a)) := by
  rw [S.state_shift, Paths.root_eq]

theorem flag_iff (w a : Tail.Window) : flag (S.state w) a = true ↔ w + a ∈ box S.points := by
  rw [flag, S.mark]
  simp only [sensor, decide_eq_true_iff]

theorem rank_at (w : Tail.Window) (j i : ℤ) :
    (system B).rank (S.state w) j i =
      rank S.points (w.1+j) (S.board.tag w i) - w.2 :=
  S.board.scene_rank _ _ _ _

theorem rank_tag (w : Tail.Window) (i : ℤ) :
    rank S.points w.1 (S.board.tag w i) = i + w.2 :=
  S.board.rank_tag _ _

theorem swap_iff (w : Tail.Window) (j i k : ℤ) :
    (system B).Swap (S.state w) j i k ↔
      Swap S.points (w.1+j) (S.board.tag w i) (S.board.tag w k) := by
  simp only [Flow.Swap, S.rank_at, Projection.Raw.Swap, Flip, sub_lt_sub_iff_right, add_assoc]

theorem member (w : Tail.Window) (i : ℤ) (hi : flag (S.state w) (0,i) = true) :
    Projection.live S.points (S.board.tag w i) := by
  have he := (mem_box.mp ((S.flag_iff _ _).mp hi)).2
  rw [← live_iff (j := w.1) S.regular, S.rank_tag, add_comm]
  exact he

theorem point_mem (w : Tail.Window) (i : ℤ) (hi : flag (S.state w) (0,i) = true) :
    S.pointAt w i ∈ S.points := (point_spec S.regular (S.member w i hi)).1

theorem valid_time (w : Tail.Window) (j : ℤ) (hj : flag (S.state w) (j,0) = true) :
    valid S.points (w.1+j) := (mem_box.mp ((S.flag_iff _ _).mp hj)).1

theorem horiz_read (w : Tail.Window) (i : ℤ) (hi : flag (S.state w) (0,i) = true) :
    horiz (S.state w) i = (S.pointAt w i).re := by
  have hb : |(S.pointAt w i).re| ≤ |B| :=
    (Complex.abs_re_le_norm _).trans ((S.bound _ (S.point_mem w i hi)).trans (le_abs_self B))
  have he : S.board.tag (w + (0,i)) 0 = S.board.tag w i := by
    apply (S.board.bij w.1).1
    have h := S.board.rank_tag (w+(0,i)) 0
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add] at h
    rw [S.board.rank_tag w i, h, add_comm]
  rw [horiz, S.mark]
  simp only [sensor, pointAt, he]
  change (Set.projIcc _ _ _ (S.pointAt w i).re).val = _
  rw [Set.projIcc_of_mem _ (abs_le.mp hb)]
  rfl

end Sheet

end Drawing

end Directions.BandGap.Lift.Rank.Wild
