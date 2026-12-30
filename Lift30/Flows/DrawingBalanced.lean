/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingLimit

/-!
# A single step is a matching, without a global translation
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

namespace Projection
open Wiring

theorem swap_of_move {P : Finset ℂ} {j i : ℤ} (hp : Clean P)
    (hm : rank P (j+1) i ≠ rank P j i) : ∃ k, Swap P j i k := by
  have hj : valid P j := by
    by_contra h
    exact hm (no_step h i)
  have hi : live P i := by
    by_contra h
    rw [rank_ext h,rank_ext h] at hm
    exact hm rfl
  have ha : fires P (column P j) (point P i) := by
    by_contra h
    rw [rank_eq hi,rank_eq hi,column_succ hj] at hm
    exact hm (idle (point_spec hp hi).1 h)
  obtain ⟨y,he⟩ := ha
  refine ⟨_,swap_of_edge hp hj hi (place_live hp (first P) he.snd) ?_⟩
  rwa [point_place hp he.snd]

end Projection

namespace Drawing
open Projection
variable {B : ℝ}

theorem Sheet.balanced (S : Sheet B) (w : Tail.Window)
    (hm : (system B).rank (S.state w) 1 0 ≠ 0) :
    (system B).Swap (S.state w) 0 0 1 ∨ (system B).Swap (S.state w) 0 (-1) 0 := by
  rw [S.rank_at] at hm
  have hs := S.rank_tag w 0
  obtain ⟨k,hk⟩ := swap_of_move (j:=w.1) (i:=S.board.tag w 0) S.regular (by omega)
  have he := (swap_positions S.regular hk).2.2
  rw [S.swap_iff,S.swap_iff,add_zero]
  have ht (i : ℤ) (hi : rank S.points w.1 k = i+w.2) : S.board.tag w i = k :=
    rank_injective S.regular _ ((S.rank_tag w i).trans hi.symm)
  rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp he with h|h
  · right
    rw [ht (-1) (by omega)]
    exact hk.symm
  left
  rw [ht 1 (by omega)]
  exact hk

theorem Reads.balanced {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
    (h : Reads x S w) (hm : (system B).rank x 1 0 ≠ 0) :
    (system B).Swap x 0 0 1 ∨ (system B).Swap x 0 (-1) 0 := by
  obtain ⟨n,hn,hl,hr⟩ := ((h.ranks 1 0).and ((h.ranks 1 (-1)).and (h.ranks 1 1))).exists
  have hb := (S n).balanced (w n) (hn.trans_ne hm)
  simpa only [Flow.Swap,Flip,zero_add,Flow.initial,hn,hl,hr] using hb

end Drawing
end Directions.BandGap.Lift.Rank

