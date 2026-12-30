/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildTriangle
public import Frontier.Flows.WildMarks
public import Lift30.Ranks.RankDial

/-!
# The principal time scale when three velocities are visible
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

def Visible (x : State B) : Prop :=
  ∀ ⦃i k⦄, (system B).speed x i ≠ (system B).speed x k → horiz x i ≠ horiz x k

variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

def Slope (S : ℕ → Sheet B) (w : ℕ → Tail.Window) : Clock :=
  fun n => (S n).atTime (w n)

def Xcoord (S : ℕ → Sheet B) (w : ℕ → Tail.Window) : Clock :=
  fun n i => ((S n).pointAt (w n) i).re

def Ycoord (S : ℕ → Sheet B) (w : ℕ → Tail.Window) : Clock :=
  fun n i => ((S n).pointAt (w n) i).im

namespace Reads

theorem horizontal (h : Reads x S w) (i : ℤ) :
    Tendsto (fun n => Xcoord S w n i) atTop (𝓝 (horiz x i)) := by
  apply (((continuous_horiz i).tendsto x).comp h.conv).congr'
  filter_upwards [h.flags (0,i)] with n hn
  exact (S n).horiz_read _ _ hn

theorem realizes (h : Reads x S w) (hd : (system B).Travelling x) :
    Realizes ((system B).grid x) ((system B).speed x) (Slope S w) (Xcoord S w) (Ycoord S w) := by
  intro i k hi
  filter_upwards [h.swap (hd.contacts hi)] with n hn
  exact (S n).meet_at _ hn

theorem peak (h : Reads x S w) (hd : (system B).Travelling x)
    (hw : Windows ((system B).grid x) ((system B).speed x) ((system B).speed x))
    (hv : Visible x) (h₃ : (system B).Three x) : Peak (clockData x) (pivot (clockData x)) := by
  apply pivot_peak
  exact h₃.maximum hd h.single hw
    ((h.realizes hd).triangles h.observes.reads h.horizontal hv)

end Reads

end Drawing

end Directions.BandGap.Lift.Rank.Wild
