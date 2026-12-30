/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRecovered
public import Frontier.Windows.AnglePower

/-!
# Exact physical columns for every fixed offset in a deep sample
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {z u : ℤ → ℝ} {g : ℕ → ℝ} {i k l j a b : ℤ}


def bead (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (n : ℕ) (i : ℤ) :=
  (S n).pointAt (w n) i

def col (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (n : ℕ) (j : ℤ) :=
  column (S n).points ((w n).1+j)

def cut (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (n : ℕ) (i k : ℤ) :=
  tick (S n).points (bead S w n i) (bead S w n k)

theorem Reads.mem (h : Reads x S w) (i : ℤ) :
    ∀ᶠ n in atTop, bead S w n i ∈ (S n).points := by
  filter_upwards [h.flags (0,i)] with n hn
  exact (S n).point_mem _ _ hn

theorem Reads.ne (h : Reads x S w) (he : i ≠ k) :
    ∀ᶠ n in atTop, bead S w n i ≠ bead S w n k := by
  filter_upwards [h.flags (0,i),h.flags (0,k)] with n hi hk
  exact fun he' => he (((S n).board.tag_bij (w n)).1 (point_injective (S n).regular
    ((S n).member _ _ hi) ((S n).member _ _ hk) he'))

theorem Reads.column_tilt (h : Reads x S w) (j : ℤ) :
    ∀ᶠ n in atTop, tilt (S n).points (col S w n j) = Slope S w n j := by
  filter_upwards [h.valid j] with n hn
  obtain ⟨ha,hb⟩ := Angles.tilt_rank (column_lt hn)
  obtain ⟨hc,hd⟩ := time_spec hn
  exact Grid.rank_inj _ ha hc (hb.trans hd.symm)

theorem Reads.col_diff (h : Reads x S w) (j k : ℤ) :
    ∀ᶠ n in atTop, (col S w n j:ℤ) - col S w n k = j-k := by
  filter_upwards [h.valid j,h.valid k] with n hj hk
  rw [col,col,column_eq hj,column_eq hk]
  have := hj.1
  have := hk.1
  omega

theorem Reads.cut_eq (h : Reads x S w) (hs : (system B).Swap x j i k) :
    ∀ᶠ n in atTop, cut S w n i k = col S w n j := by
  filter_upwards [h.swap hs] with n hn
  exact (swap_edge (S n).regular (((S n).swap_iff _ _ _ _).mp hn)).at_tick

theorem Reads.col_close (h : Reads x S w) (j k : ℤ) :
    ∀ᶠ n in atTop, Angles.Column (S n).points n (col S w n k) (col S w n j) := by
  filter_upwards [h.valid j,h.column_tilt j,h.col_diff j k,eventually_ge_atTop (j-k).natAbs]
    with n hj ht he hn
  refine ⟨⟨by omega,by omega⟩,column_lt hj,?_⟩
  rw [ht]
  exact bounded _ _

end Drawing

end Directions.BandGap.Lift.Rank.Wild
