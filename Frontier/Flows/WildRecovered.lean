/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildBoth
public import Frontier.Flows.WildAxes

/-!
# Simultaneous physical recovery at every sampled board with three velocities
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

variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

structure Recovered (x : State B) (z u : ℤ → ℝ) : Prop where
  regular : Regular x
  many : (system B).Three x
  horizontal : OppositeOrder ((system B).speed x) z
  equal : ∀ i k, (system B).speed x i = (system B).speed x k ↔ z i = z k
  vertical : TwoEnds u
  ordered : Monotone u
  escapes : Escapes (watch x)
  increasing : Monotone (watch x)
  zero : watch x 0 = 0
  unit : watch x (hand x+1) - watch x (hand x) = 1
  meets : Matches ((system B).grid x) ((system B).speed x) z u (watch x)
  levels : Levels ((system B).grid x) z u (watch x)

theorem Reads.recover (h : Reads x S w) (hr : Regular x) (h₃ : (system B).Three x)
    {a b : ℤ} (hab : (system B).speed x b < (system B).speed x a) :
    let z := anchored (Xcoord S w) a b
    let g := unitAt S w a b (hand x)
    ∃ u, Recovered x z u ∧ (∀ᶠ n in atTop, 0 < g n) ∧ Projects S w z u (watch x) g := by
  obtain ⟨hm,hs⟩ := h.model hr h₃
  obtain ⟨k,_,hk,_⟩ := h₃.other 0
  have hx := hm.opposite hab
  have hc := hm.limit
  have hlim := hm.anchored_limit hab.ne'
  obtain ⟨u,hu,he⟩ := (hm.scaled_realizes a b).limit hlim hc hk
  have hg : ∀ᶠ n in atTop, 0 < unitAt S w a b (hand x) n := by
    filter_upwards [hm.order hab,h.observes.pos (hand x)] with n hn hp
    exact mul_pos hp (sub_pos.mpr hn)
  have hp := projects_scaled hc hlim hu
  have hl := h.order hp hg
  have hz := hc.zero
  have h₀ : ∀ i, ((system B).grid x).rank 0 i = i := (system B).initial x
  have hmono : Monotone u := by
    intro i k hik
    rcases hik.eq_or_lt with rfl | hk
    · exact le_rfl
    simpa only [hz,zero_mul,sub_zero] using hl (j := 0) (i := i) (k := k) (by simpa only [h₀])
  have ht := hc.mono h.observes.reads
  have hpos : ∃ j, 0 < watch x j := by
    obtain ⟨j,hj⟩ := hs.exists
    exact ⟨(j:ℤ)+1,hz ▸ (ht (show (0:ℤ) ≤ j by omega)).trans_lt hj⟩
  obtain ⟨p,q,r,h₁,h₂⟩ := h₃.sorted
  have hw := hr.typical.speeds
  have hτ := he.unbounded_watch hx hmono hl hw h₁ h₂ ht hpos
  have hb (i k : ℤ) := hr.typical.separates.parallel (i := i) (k := k) hl hτ
  have hv := (hx.bands hb h₁ h₂).ends hw hl hmono ht hpos
  refine ⟨u,⟨hr,h₃,hx,?_,hv,hmono,hτ,ht,hz,hc.unit h.observes.reads,he,hl⟩,hg,hp⟩
  intro i k
  refine ⟨hb i k,fun hh => ?_⟩
  by_contra hi
  rcases lt_or_gt_of_ne hi with h|h
  · exact (hx h).ne' hh
  exact (hx h).ne hh

end Drawing

end Directions.BandGap.Lift.Rank.Wild
