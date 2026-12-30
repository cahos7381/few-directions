/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSubpower

/-!
# The true column of a repeated velocity leaves every fixed window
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


def indexGap (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (i k : ℤ) (n : ℕ) : ℕ :=
  ((cut S w n i k:ℤ)-col S w n 0).natAbs

theorem Reads.swap_iff (h : Reads x S w) (j i k : ℤ) :
    ∀ᶠ n in atTop, ((system B).Swap ((S n).state (w n)) j i k ↔ (system B).Swap x j i k) := by
  filter_upwards [h.ranks j i,h.ranks j k,h.ranks (j+1) i,h.ranks (j+1) k] with n hi hk hi' hk'
  unfold Flow.Swap Flip
  rw [hi,hk,hi',hk']

theorem Reads.no_fixed (h : Reads x S w) (hi : i ≠ k)
    (hj : ¬ (system B).Swap x j i k) :
    ∀ᶠ n in atTop, (cut S w n i k:ℤ)-col S w n 0 ≠ j := by
  filter_upwards [h.swap_iff j i k,h.col_diff j 0,h.valid j,h.flags (0,i),h.flags (0,k),
    h.mem i,h.mem k,h.ne hi] with n he ht hv hi' hk' h₁ h₂ h₃ hn
  apply hj
  apply he.mp
  apply ((S n).swap_iff _ _ _ _).mpr
  apply swap_of_edge (S n).regular hv ((S n).member _ _ hi') ((S n).member _ _ hk')
  exact ⟨h₁,h₂,h₃,show cut S w n i k = col S w n j by omega⟩

theorem Reads.escapes (h : Reads x S w) (hi : i ≠ k)
    (hj : ∀ j, ¬ (system B).Swap x j i k) : Tendsto (indexGap S w i k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  filter_upwards [(eventually_all_finset (Icc (-(L:ℤ)) L)).mpr
    (fun j _ => h.no_fixed hi (hj j))] with n hn
  by_contra hh
  unfold indexGap at hh
  exact hn _ (mem_Icc.mpr (show -(L:ℤ) ≤ (cut S w n i k:ℤ) - col S w n 0 ∧
    (cut S w n i k:ℤ) - col S w n 0 ≤ L by omega)) rfl

def Harmless (S : ℕ → Sheet B) (w : ℕ → Tail.Window) :=
  ∀ n, w n ∉ excluded (S n).points n (alarms (S n).points n)

theorem RealRead.near_if (h : RealRead x S w z u g) (ha : Harmless S w)
    (he : (system B).speed x i = (system B).speed x k)
    (hi : i ≠ k) (hs : (system B).Swap x a i l) :
    ∀ᶠ n in atTop, Angles.Doubles (S n).points (bead S w n i) (bead S w n k) →
      indexGap S w i k n ≤ rootBound n (S n).points.card + a.natAbs := by
  filter_upwards [h.witness he hi hs,h.data.skipPairs ha hs,h.data.col_diff a 0]
    with n hw hn hc hd
  have ht : ¬ apart (rootBound n (S n).points.card) (col S w n a) (cut S w n i k) :=
    fun ht => hn (hw _ hd ht)
  unfold indexGap
  unfold apart at ht
  omega

end Drawing

end Directions.BandGap.Lift.Rank.Wild
