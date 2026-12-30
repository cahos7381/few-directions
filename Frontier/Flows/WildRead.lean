/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildOrder
public import Frontier.Flows.WildMoment

/-!
# Readout of positions and physical times at an event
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

namespace Sheet

variable (S : Sheet B)

theorem horiz_move (w : Tail.Window) (t k i : ℤ) :
    horiz ((system B).root (S.state w) t k) ((system B).rank (S.state w) t i - k) =
      horiz (S.state w) i := by
  rw [Paths.root_eq, horiz, horiz, shift, S.mark, S.mark]
  simp only [sensor, pointAt]
  have he : w + ((t,k) + (0,(system B).rank (S.state w) t i-k)) =
      w + (t,S.board.action.rank w t i) := by
    rw [S.rank_at, Board.rank_eq]
    apply congrArg (w + ·)
    ext <;> simp [board]
  rw [he, Board.same_tag]
  have hi : S.board.tag (w + (0,i)) 0 = S.board.tag w i := by
    have h := S.board.same_tag w 0 i
    rw [S.board.action.initial] at h
    exact h
  rw [hi]

theorem clock_shift (w : Tail.Window) (e h : ℤ) :
    clockData (S.state w) e h =
      (Set.projIcc 0 1 zero_le_one
        (S.gap (w.1+e) / (S.gap (w.1+e)+S.gap (w.1+h))) : ℝ) := by
  rw [clockData, S.mark]
  simp only [sensor, Prod.fst_add, add_assoc, add_sub_cancel]

theorem rotate (w : Tail.Window) (t k : ℤ) :
    Rotated (clockData (S.state w)) (clockData ((system B).root (S.state w) t k)) t := by
  intro e h
  rw [S.state_root, S.clock_shift, S.clock_shift]
  simp only [Prod.fst_add, add_assoc]

theorem increasing (w : Tail.Window) {i j : ℤ} (h : i < j)
    (hi : flag (S.state w) (i,0) = true) (hj : flag (S.state w) (j,0) = true) :
    S.atTime w i < S.atTime w j :=
  Projection.Raw.strict (S.valid_time w i hi) (S.valid_time w j hj) (by omega)

theorem read_gap (w : Tail.Window) (e h : ℤ)
    (he : S.atTime w e < S.atTime w (e+1)) (hh : S.atTime w h < S.atTime w (h+1)) :
    clockData (S.state w) e h =
      (S.atTime w (e+1)-S.atTime w e) /
        ((S.atTime w (e+1)-S.atTime w e) + (S.atTime w (h+1)-S.atTime w h)) := by
  have he' := sub_pos.mpr he
  have hh' := sub_pos.mpr hh
  rw [S.clock_shift]
  have hf : ∀ i : ℤ, S.gap (w.1+i) = S.atTime w (i+1)-S.atTime w i :=
    fun i => by simp [gap, atTime, add_assoc]
  rw [hf, hf, Set.projIcc_of_mem]
  exact ⟨(div_pos he' (add_pos he' hh')).le,
      (div_le_one (add_pos he' hh')).mpr (le_add_of_nonneg_right hh'.le)⟩

theorem order_at (w : Tail.Window) {t i k : ℤ} (hs : (system B).Swap (S.state w) t i k)
    (hl : (system B).rank (S.state w) t i < (system B).rank (S.state w) t k) :
    (S.pointAt w i).re < (S.pointAt w k).re := by
  rw [S.rank_at, S.rank_at, sub_lt_sub_iff_right] at hl
  exact (horizontal S.regular ((S.swap_iff _ _ _ _).mp hs)).mp hl

theorem meet_at (w : Tail.Window) {t i k : ℤ} (hs : (system B).Swap (S.state w) t i k) :
    (S.pointAt w i).im - (S.pointAt w k).im =
      ((S.pointAt w i).re - (S.pointAt w k).re) * S.atTime w t :=
  vertical S.regular ((S.swap_iff _ _ _ _).mp hs)

theorem code_at (w : Tail.Window) {t i k : ℤ} (hs : (system B).Swap (S.state w) t i k) :
    code (S.pointAt w k - S.pointAt w i) = wrap (S.atTime w t) := by
  have he : slope (S.pointAt w i) (S.pointAt w k) = S.atTime w t :=
    (Projection.Raw.swap_info S.regular ((S.swap_iff _ _ _ _).mp hs)).2.2.2.2
  rw [← he]
  rcases lt_or_gt_of_ne (((system B).bij (S.state w) t).1.ne hs.ne) with hl|hl
  · exact (slope_code (S.order_at w hs hl)).symm
  rw [slope_symm, code_sub_swap]
  exact (slope_code (S.order_at w hs.symm hl)).symm

theorem single (w : Tail.Window) : (system B).Single (S.state w) := by
  intro i k t u ht hu
  exact add_left_cancel <| Projection.Raw.single S.regular
    ((S.swap_iff _ _ _ _).mp ht) ((S.swap_iff _ _ _ _).mp hu)

end Sheet

end Drawing

end Directions.BandGap.Lift.Rank.Wild
