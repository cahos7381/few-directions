/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildUnbounded

/-!
# Relative physical coordinates for a raw sweep without a fixed collinearity cap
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

structure Regular (x : State B) : Prop where
  typical : Typical x
  localHits : Local ((system B).grid x) ((system B).speed x)
  returns : (∃ i, Peak (clockData x) i) → Recover.Peaks (clockData x)

theorem Weak.regular {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
    {ν : ProbabilityMeasure (State B)} (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Regular x := by
  filter_upwards [e.typical,e.stationary.local_hits e.integrable_step,e.peaks] with x ht hl hp
  exact ⟨ht,hl,hp⟩

theorem Reads.model (h : Reads x S w) (hr : Regular x) (h₃ : (system B).Three x) :
    Realization ((system B).grid x) ((system B).speed x) (watch x)
      (Slope S w) (Xcoord S w) (Ycoord S w) (hand x) ∧ Ringing (watch x) := by
  have hd := hr.typical.moves
  have hw := hr.typical.speeds
  have hp := h.principal hd hw h₃
  have hc : Calibrates (Slope S w) (hand x) (watch x) := h.observes.calibrate hp
  have hg := hd.grid h.single
  have hh := hr.returns ⟨_,hp⟩
  have hr' := sounding hh h.observes
  refine ⟨⟨⟨h₃.diverse,hg,hr.localHits.sparse (hh.fiber h.observes),
    hw.supply hg (hc.mono h.observes.reads) hr'⟩,h.realizes hd,h.ranked hd,hc⟩,hr'⟩

def unitAt (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (a b e : ℤ) (n : ℕ) :=
  edge (Slope S w) n e * (Xcoord S w n b-Xcoord S w n a)

def Projects (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (z u τ : ℤ → ℝ) (g : ℕ → ℝ) :=
  ∀ (j i k : ℤ), Tendsto (fun n => levelDiff S w j i k n / g n)
    atTop (𝓝 ((u i - τ j*z i)-(u k - τ j*z k)))

theorem projects_scaled {a b e : ℤ} {u z τ : ℤ → ℝ} (hc : Calibrates (Slope S w) e τ)
    (hx : ∀ i, Tendsto (fun n => scaled (Xcoord S w) a b (Xcoord S w) n i) atTop (𝓝 (z i)))
    (hu : Converges (Slope S w) (scaled (Xcoord S w) a b (Xcoord S w))
      (scaled (Xcoord S w) a b (Ycoord S w)) e u) :
    Projects S w z u τ (unitAt S w a b e) := by
  intro j i k
  apply (((hu i).sub ((hc j).mul (hx i))).sub ((hu k).sub ((hc j).mul (hx k)))).congr'
  filter_upwards with n
  simp only [Rank.ordinate,scaled,lag,unitAt,levelDiff,level,edge,Xcoord,Ycoord,Slope,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem Reads.order {z u τ : ℤ → ℝ} {g : ℕ → ℝ} (h : Reads x S w) (hp : Projects S w z u τ g)
    (hg : ∀ᶠ n in atTop, 0 < g n) :
    Levels ((system B).grid x) z u τ := by
  intro j i k hj
  apply sub_nonpos.mp
  apply le_of_tendsto (hp j i k)
  filter_upwards [h.ranks j i,h.ranks j k,h.flags (0,i),h.flags (0,k),h.valid j,hg]
    with n hi hk hi' hk' hv hp'
  apply div_nonpos_of_nonpos_of_nonneg _ hp'.le
  apply sub_nonpos.mpr
  apply level_order (S n).regular hv ((S n).member _ _ hi') ((S n).member _ _ hk')
  change (system B).rank x j i < (system B).rank x j k at hj
  rw [← hi,← hk, Sheet.rank_at, Sheet.rank_at, sub_lt_sub_iff_right] at hj
  exact hj

end Drawing

end Directions.BandGap.Lift.Rank.Wild
