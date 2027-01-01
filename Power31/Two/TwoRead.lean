/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoOrigins
public import Power31.Two.TwoScreen

/-!
# Exact orders at finite physical labels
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
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

open TwoObserver
variable {a d : ℤ} {N A b : ℕ}

theorem Reads.earlier (hr : Reads x S w) (ht : Typical x)
    (hv : (system B).speed x d < (system B).speed x a) :
    ∀ᶠ n in atTop, (bead S w n a).re < (bead S w n d).re := by
  let t := (system B).contact x d a
  have hs := ht.moves.contacts hv.ne
  have hh : (system B).rank x t a < (system B).rank x t d :=
    (ht.moves.before hr.single hv _).mpr le_rfl
  filter_upwards [hr.ranks t a,hr.ranks t d,hr.flags (0,a),hr.flags (0,d),hr.cut_eq hs]
    with n ha hd ha' hd' hc
  rw [←ha,←hd,(S n).rank_at,(S n).rank_at,sub_lt_sub_iff_right] at hh
  have ho := (rank_order (S n).regular ((S n).member _ _ ha') ((S n).member _ _ hd') _).mp hh
  change precedes _ (col S w n t) (bead S w n a) (bead S w n d) at ho
  rcases ho with h|h
  · exact h.1
  exfalso
  have hl : cut S w n d a < col S w n t := by
    rw [cut,tick_symm]
    exact h.2
  exact hl.ne hc

theorem Reads.mixed (hr : Reads x S w) (ht : Typical x)
    (hv : (system B).speed x a ≠ (system B).speed x d) {f : ℕ → ℕ}
    (hf : Tendsto f atTop atTop) :
    ∀ᶠ n in atTop, ((cut S w n a d:ℤ) - col S w n 0 = (system B).contact x a d) ∧
      delta (col S w n 0) (cut S w n a d) ≤ f n ∧
      ((bead S w n a).re < (bead S w n d).re ↔ (system B).speed x d < (system B).speed x a) := by
  let t := (system B).contact x a d
  have he : ∀ᶠ n in atTop,
      (bead S w n a).re < (bead S w n d).re ↔ (system B).speed x d < (system B).speed x a := by
    rcases hv.lt_or_gt with h|h
    · exact (hr.earlier ht h).mono fun n hn => iff_of_false hn.not_gt h.not_gt
    exact (hr.earlier ht h).mono fun n hn => iff_of_true hn h
  filter_upwards [hr.cut_eq (ht.moves.contacts hv),hr.col_diff t 0,
    hf.eventually (eventually_ge_atTop t.natAbs),he] with n hn hs ht' he'
  rw [hn]
  refine ⟨by rw [sub_zero] at hs;exact hs,?_,he'⟩
  dsimp only [t] at hs ht'
  unfold delta
  omega

structure Atlas (x : State B) (P : Finset ℂ) (i : ℕ) (r : ℤ)
    (N A b : ℕ) (Q : ℤ → ℂ) : Prop where
  read : ∀ a ∈ Tail.axis N, Q a ∈ P ∧ place P i (Q a) = a+r
  mixed : ∀ a ∈ Tail.axis N, ∀ d ∈ Tail.axis N, (system B).speed x a ≠ (system B).speed x d →
    (tick P (Q a) (Q d):ℤ) - i = (system B).contact x a d ∧
    delta i (tick P (Q a) (Q d)) ≤ A ∧
    ((Q a).re < (Q d).re ↔ (system B).speed x d < (system B).speed x a)
  far : ∀ a ∈ Tail.axis N, ∀ d ∈ Tail.axis N, a ≠ d →
    (system B).speed x a = (system B).speed x d → b+N < delta i (tick P (Q a) (Q d))

theorem Reads.atlas (hr : Reads x S w) (ht : Typical x) {f : ℕ → ℕ}
    (hf : Tendsto f atTop atTop) (N b : ℕ) :
    ∀ᶠ n in atTop, Atlas x (S n).points (col S w n 0) (w n).2 N (f n) b (bead S w n) := by
  have hm : ∀ᶠ n in atTop, ∀ a ∈ Tail.axis N, ∀ d ∈ Tail.axis N,
      (system B).speed x a ≠ (system B).speed x d →
      (cut S w n a d:ℤ) - col S w n 0 = (system B).contact x a d ∧
      delta (col S w n 0) (cut S w n a d) ≤ f n ∧
      ((bead S w n a).re < (bead S w n d).re ↔ (system B).speed x d < (system B).speed x a) := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun d _ => ?_
    by_cases hh : (system B).speed x a = (system B).speed x d
    · exact Eventually.of_forall fun _ h => (h hh).elim
    exact (hr.mixed ht hh hf).mono fun _ hn _ => hn
  have hh : ∀ᶠ n in atTop, ∀ a ∈ Tail.axis N, ∀ d ∈ Tail.axis N, a ≠ d →
      (system B).speed x a = (system B).speed x d → b+N < delta (col S w n 0) (cut S w n a d) := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun d _ => ?_
    by_cases h : a = d
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    by_cases hv : (system B).speed x a = (system B).speed x d
    · filter_upwards [hr.remote ht.separates h hv 0 (b+N)] with n hn _ _
      unfold Angles.Close at hn
      unfold delta
      omega
    exact Eventually.of_forall fun _ _ he => (hv he).elim
  filter_upwards [hm,hh,(eventually_all_finset (Tail.axis N)).mpr fun a _ => hr.flags (0,a)]
    with n hm hh hp
  refine ⟨fun a ha => ⟨(S n).point_mem _ _ (hp a ha),?_⟩,hm,hh⟩
  unfold col
  rw [add_zero]
  exact (rank_value (S n).regular ((S n).member _ _ (hp a ha)) (w n).1).symm.trans
    ((S n).rank_tag _ _)

end Drawing

end Directions.BandGap.Lift.Rank.Wild
