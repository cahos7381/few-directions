/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildOffset

/-!
# Repeated velocities occur at diverging subpower distance in the true direction order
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


theorem root_subpower {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Subpower (fun n => rootBound n (f n)) f := by
  let b := fun n => rootBound n (f n)-1
  apply subpower_shift (b := b) hf _ 1 (Eventually.of_forall (fun n => by unfold b; omega))
  intro k
  filter_upwards [hf.eventually (eventually_ge_atTop 2),eventually_ge_atTop k] with n hn hk
  by_cases h : rootBound n (f n) ≤ 1
  · have he : b n ≤ 1 := by unfold b;omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_left he k) (by rw [one_pow]; omega)
  have hb : 0 < b n := by unfold b;omega
  exact (Nat.pow_le_pow_right hb (show k ≤ n+1 by omega)).trans_lt
    (small_root (show b n < rootBound n (f n) by unfold b;omega))

structure Located (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (i k : ℤ) : Prop where
  far : Tendsto (indexGap S w i k) atTop atTop
  close : Subpower (indexGap S w i k) (fun n => (S n).points.card)

theorem RealRead.location (h : RealRead x S w z u g) (ha : Harmless S w)
    (hn : Tendsto (fun n => (S n).points.card) atTop atTop)
    (he : (system B).speed x i = (system B).speed x k) (hi : i ≠ k) :
    Located S w i k := by
  have ht := h.model.regular.typical
  obtain ⟨l,_,hl,_⟩ := h.model.many.other i
  have hl' : (system B).speed x k ≠ (system B).speed x l := he ▸ hl
  let a := (system B).contact x i l
  let b := (system B).contact x k l
  refine ⟨h.data.escapes hi (fun _ hs => ht.separates _ _ _ hs he),?_⟩
  apply subpower_shift hn (root_subpower hn) (a.natAbs+b.natAbs)
  filter_upwards [h.near_if ha he hi (ht.moves.contacts hl),
    h.near_if ha he.symm hi.symm (ht.moves.contacts hl'),h.data.ne hi] with n h₁ h₂ hne
  rcases Angles.pair_scale (S n).points hne with h|h
  · have hh := h₁ h
    unfold a b
    omega
  have hh := h₂ h
  have hs : indexGap S w k i n = indexGap S w i k n := by
    unfold indexGap cut
    rw [tick_symm]
  rw [hs] at hh
  unfold a b
  omega

end Drawing

end Directions.BandGap.Lift.Rank.Wild
