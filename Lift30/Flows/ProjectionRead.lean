/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionSwap

/-!
# Lexicographic projection order and real coordinates of finite exchanges
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring

variable {P : Finset ℂ} {i j k : ℤ} {x y : ℂ}

theorem at_level (hp : Clean P) (hs : Swap P j i k) :
    level (time P j) (point P i) = level (time P j) (point P k) := by
  have he := swap_edge hp hs
  rw [edge_time (swap_valid hs) he]
  exact hp.level_eq he.fst he.snd he.ne

theorem horizontal (hp : Clean P) (hs : Swap P j i k) :
    rank P j i < rank P j k ↔ (point P i).re < (point P k).re := by
  obtain ⟨hi,hk⟩ := swap_live hp hs
  rw [rank_order hp hi hk,beforeAt,(swap_edge hp hs).at_tick]
  simp

theorem vertical (hp : Clean P) (hs : Swap P j i k) :
    (point P i).im - (point P k).im =
    ((point P i).re - (point P k).re)*time P j := by
  have he := at_level hp hs
  unfold level at he
  linarith only [he]

theorem swap_positions (hp : Clean P) (hs : Swap P j i k) :
    rank P (j+1) i = rank P j k ∧ rank P (j+1) k = rank P j i ∧
      |rank P j i - rank P j k| = 1 := by
  obtain ⟨hi,hk⟩ := swap_live hp hs
  have he := swap_edge hp hs
  obtain ⟨ha,_,hb,hc⟩ := hp.swap he
  have hd := (hp.swap he.flip).2.2.2
  rw [rank_eq hi,rank_eq hi,rank_eq hk,rank_eq hk,column_succ (swap_valid hs)]
  exact ⟨hc,hd,by rw [hb]; rcases ha with ha|ha <;> rw [ha] <;> simp⟩

theorem meet (hp : Clean P) (hi : live P i) (hk : live P k) (hne : i ≠ k)
    (hh : |slope (point P i) (point P k)| ≤ 1) : ∃ j, Swap P j i k := by
  obtain ⟨j,hj,he⟩ := inside (point_spec hp hi).1 (point_spec hp hk).1
    (fun hh => hne (point_injective hp hi hk hh)) hh
  exact ⟨j,swap_of_edge hp hj hi hk he⟩

end Directions.BandGap.Lift.Rank.Projection

