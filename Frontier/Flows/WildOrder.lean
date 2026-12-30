/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildBox

/-!
# The lexicographic order in the physical sweep
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection.Raw

open Wiring Function

variable {P : Finset ℂ} {i j k l : ℤ} {x y : ℂ}

theorem at_level (hp : Clean P) (hs : Swap P j i k) :
    level (time P j) (point P i) = level (time P j) (point P k) := by
  have he := swap_edge hp hs
  rw [edge_time (swap_valid hs) he]
  exact hp.level_eq he.fst he.snd he.ne

theorem horizontal (hp : Clean P) (hs : Swap P j i k) :
    rank P j i < rank P j k ↔ (point P i).re < (point P k).re := by
  obtain ⟨hi,hk⟩ := swap_live hp hs
  rw [rank_order hp hi hk,precedes,(swap_edge hp hs).at_tick]
  simp

theorem vertical (hp : Clean P) (hs : Swap P j i k) :
    (point P i).im - (point P k).im =
    ((point P i).re - (point P k).re)*time P j := by
  have he := at_level hp hs
  unfold level at he
  linarith only [he]

theorem level_order (hp : Clean P) (ht : valid P j) (hi : live P i) (hk : live P k)
    (hl : rank P j i < rank P j k) :
    level (time P j) (point P i) ≤ level (time P j) (point P k) := by
  rw [rank_order hp hi hk] at hl
  obtain ⟨hs,he⟩ := time_spec ht
  rcases hl with ⟨ha,hb⟩|⟨ha,hb⟩
  · by_contra! h
    have hm : slope (point P i) (point P k) ∈ slopeSet P :=
      (show Edge P (tick P (point P i) (point P k)) (point P i) (point P k) from
        ⟨(point_spec hp hi).1,(point_spec hp hk).1,ne_of_apply_ne _ ha.ne,rfl⟩).mem
    have hu := Grid.rank_strict hm ((level_lt_right ha).2.mp h)
    rw [he] at hu
    exact hb.not_gt hu
  by_contra! h
  have hu := Grid.rank_mono (slopeSet P) ((level_lt_right ha).1.mp h).le
  rw [he] at hu
  rw [tick_symm] at hb
  exact hb.not_ge hu

end Directions.BandGap.Lift.Rank.Projection.Raw
