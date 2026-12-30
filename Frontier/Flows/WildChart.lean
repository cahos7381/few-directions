/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildParallel

/-!
# A physical chart from a stationary limit with visible velocities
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

def hand (x : State B) := pivot (clockData x)
def watch (x : State B) := dial (clockData x)

structure Typical (x : State B) : Prop where
  moves : (system B).Travelling x
  separates : (system B).Separated x
  speeds : Windows ((system B).grid x) ((system B).speed x) ((system B).speed x)
  abscissae : Windows ((system B).grid x) (horiz x) ((system B).speed x)

structure Chart (x : State B) (u : ℤ → ℝ) : Prop where
  base : Typical x
  many : (system B).Three x
  tall : Tendsto u atTop atTop
  ordered : Monotone u
  escapes : Escapes (watch x)
  increasing : Monotone (watch x)
  zero : watch x 0 = 0
  scaled : watch x (hand x+1) - watch x (hand x) = 1
  meets : Matches ((system B).grid x) ((system B).speed x) (horiz x) u (watch x)
  levels : Levels ((system B).grid x) (horiz x) u (watch x)
  equal : ∀ i k, (system B).speed x i = (system B).speed x k ↔ horiz x i = horiz x k

variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem abs_horiz (x : State B) (i : ℤ) : |horiz x i| ≤ |B| :=
  abs_le.mpr (x.2 (0,i)).2.1.property

theorem Reads.chart (h : Reads x S w) (ht : Typical x) (hv : Visible x)
    (h₃ : (system B).Three x) :
    ∃ u, Chart x u ∧ Calibrates (Slope S w) (hand x) (watch x) ∧
      Converges (Slope S w) (Xcoord S w) (Ycoord S w) (hand x) u := by
  have hc : Calibrates (Slope S w) (hand x) (watch x) :=
    h.observes.calibrate (h.peak ht.moves ht.speeds hv h₃)
  obtain ⟨k,_,hk,_⟩ := h₃.other 0
  obtain ⟨u,hu,hm⟩ := (h.realizes ht.moves).limit h.horizontal hc hk
  have hl := h.levels hc hu
  have hz := hc.zero
  have h₀ : ∀ i, ((system B).grid x).rank 0 i = i := (system B).initial x
  have hmono : Monotone u := by
    intro i k hik
    rcases hik.eq_or_lt with rfl | hk
    · exact le_rfl
    simpa only [hz, zero_mul,sub_zero] using hl (j := 0) (i := i) (k := k) (by simpa only [h₀])
  have ha := hc.mono h.observes.reads
  have he := hc.unit h.observes.reads
  have hi : watch x (hand x) < watch x (hand x+1) := by linarith
  have hall : Tendsto u atTop atTop := by
    rcases lt_or_gt_of_ne (hv hk) with hx|hx
    · exact hl.tall hmono ht.abscissae ha hx hi
    exact hl.tall hmono ht.abscissae ha hx hi
  obtain ⟨p,q,_,hp,_⟩ := h₃.sorted
  have hr := hm.escapes hall (abs_horiz x) h₀ (ht.moves.grid h.single) ht.speeds hp ha hz
  refine ⟨u,⟨ht,h₃,hall,hmono,hr,ha,hz,he,hm,hl,?_⟩,hc,hu⟩
  intro i k
  exact ⟨fun h => ht.separates.parallel hl hr h,fun he => by_contra fun hn => hv hn he⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
