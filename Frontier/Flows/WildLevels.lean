/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildOrdinate

/-!
# Finite projections converge and retain their weak order
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wiring
def Levels (d : Matrix) (x u τ : ℤ → ℝ) : Prop :=
  ∀ ⦃j i k⦄, d.rank j i < d.rank j k → u i-τ j*x i ≤ u k-τ j*x k

namespace Drawing
open Wild.Paths Projection.Raw
variable {B : ℝ} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
    {u τ : ℤ → ℝ} {e : ℤ}

def levelDiff (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (j i k : ℤ) (n : ℕ) :=
  level ((S n).atTime (w n) j) ((S n).pointAt (w n) i) -
    level ((S n).atTime (w n) j) ((S n).pointAt (w n) k)

theorem Reads.levels_limit (h : Reads x S w) (hc : Calibrates (Slope S w) e τ)
    (hu : Converges (Slope S w) (Xcoord S w) (Ycoord S w) e u) (j i k : ℤ) :
    Tendsto (fun n => levelDiff S w j i k n / edge (Slope S w) n e)
      atTop (𝓝 ((u i - τ j*horiz x i) - (u k - τ j*horiz x k))) := by
  apply (((hu i).sub ((hc j).mul (h.horizontal i))).sub
    ((hu k).sub ((hc j).mul (h.horizontal k)))).congr'
  filter_upwards with n
  simp only [Rank.ordinate,lag,levelDiff,level,edge,Xcoord,Ycoord,Slope,div_eq_mul_inv]
  ring

theorem Reads.levels (h : Reads x S w) (hc : Calibrates (Slope S w) e τ)
    (hu : Converges (Slope S w) (Xcoord S w) (Ycoord S w) e u) :
    Levels ((system B).grid x) (horiz x) u τ := by
  intro j i k hj
  apply sub_nonpos.mp
  apply le_of_tendsto (h.levels_limit hc hu j i k)
  filter_upwards [h.ranks j i,h.ranks j k,h.flags (0,i),h.flags (0,k),h.valid j,
    h.observes.pos e] with n hi hk hi' hk' hv hp
  apply div_nonpos_of_nonpos_of_nonneg _ hp.le
  apply sub_nonpos.mpr
  apply level_order (S n).regular hv ((S n).member _ _ hi') ((S n).member _ _ hk')
  change (system B).rank x j i < (system B).rank x j k at hj
  rw [← hi,← hk, Sheet.rank_at, Sheet.rank_at, sub_lt_sub_iff_right] at hj
  exact hj

end Drawing

end Directions.BandGap.Lift.Rank.Wild
