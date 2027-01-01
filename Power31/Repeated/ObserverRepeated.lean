/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverSpot

/-!
# Excluding repeated speeds in the presence of a third speed
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {x : State B}
  {p : ℕ → ℕ} {w : ℕ → Tail.Window} {z u : ℤ → ℝ} {g : ℕ → ℝ}
  {S : ℕ → Sheet B} {i k l j d : ℤ}
  {D L N T H K C a R m q I b : ℕ} {A : ℝ} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}


def Forbidden (x : State B) :=
  ∀ L : ℕ, ∀ k d j : ℤ, (system B).Clear x L 0 0 k d j →
    (system B).speed x 0 < (system B).speed x j →
    (system B).speed x j < (system B).speed x d → False

theorem no_clear (e : Weak h φ ν) (hs : SlowLines P D) (ho : ObserverBounds P) :
    ∀ᵐ x ∂(ν : Measure (State B)), Forbidden x := by
  have hn (L C n a : ℕ) (d : ℤ) :=
    no_sight (A:=(n:ℝ)+8) e hs ho L C (by simp) (Nat.succ_pos a) d
  filter_upwards [e.single,e.deep,e.valid,e.regular,e.atomic hs,e.ray_plots hs,
    ae_all_iff.mpr (fun L => ae_all_iff.mpr fun C => ae_all_iff.mpr fun n =>
      ae_all_iff.mpr fun a => ae_all_iff.mpr (hn L C n a))]
    with x hx hd hv hr hat hp hno L k d j hc hi hj
  have ht := hr.typical
  have ha := hat (fun h => hc.1.1.1.ne (h hc.1.1.2.1))
  obtain ⟨a,ha,hb⟩ := Flow.beacon_exists ha ht.moves hx ht.separates hp ht.speeds hi hj hc.1.2.1
  obtain ⟨n,hg⟩ := gate_exists hd hv hr hi hj hc
  choose f hf using ht.moves.bounded
  let H : Finset ℤ := {0,k,d,j}
  cases a with
  | zero => omega
  | succ a =>
    exact hno L (H.sup f) n a d ⟨hg,hb,k,j,hc,fun i hi => (hf i).mono (le_sup (f:=f) hi)⟩

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

namespace Directions.BandGap.Lift.Rank.Wild.Drawing

open MeasureTheory Topology Function Average

/-- Conditional on two finite estimates for supported observations, every
weak limit of a slow-line sequence has either at most two distinct
velocities or pairwise distinct velocities almost surely. -/
theorem Weak.three_distinct {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {D : ℕ}
    {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}
    (e : Weak h φ ν) (hs : SlowLines P D) (ho : Angles.ObserverBounds P) :
    ∀ᵐ x ∂(ν : Measure (State B)), (system B).Three x → Injective ((system B).speed x) := by
  have hn (t r : ℤ) := (e.stationary.root t r).quasiMeasurePreserving.ae
    (Repeated.no_clear e hs ho)
  filter_upwards [e.typical,e.atomic hs,e.single,e.stationary.finite_swaps e.integrable_step,
    ae_all_iff.mpr fun t => ae_all_iff.mpr (hn t)] with x ht ha hx hf hno h₃
  by_contra hdup
  obtain ⟨t,r,L,k,d,j,hc,hi,hj⟩ := (ha hdup).rooted ht.moves
    (Flow.Single.finite_together hx hf) h₃ ht.separates
  exact hno t r L k d j hc hi hj

end Directions.BandGap.Lift.Rank.Wild.Drawing
