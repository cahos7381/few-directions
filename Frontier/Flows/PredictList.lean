/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.HiddenPatch
public import Frontier.Windows.BudgetRead

/-!
# Local columns and the real slopes read from them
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
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

open Projection

def palette (X : Finset ℂ) (H t : ℕ) :=
  (Icc (t-H) (t+H)).image (tilt X)

def guesses (X : Finset ℂ) (H t : ℕ) :=
  Hidden.allowed (slopeSet X) (palette X H t)

theorem palette_size (X : Finset ℂ) (H t : ℕ) :
    (palette X H t).card ≤ 2*H+1 := by
  apply card_image_le.trans
  rw [Nat.card_Icc]
  omega

theorem guesses_size (X : Finset ℂ) (H t : ℕ) :
    (guesses X H t).card ≤ Hidden.price (2*H+1) :=
  Hidden.allowed_bound _ (palette_size X H t)

variable {H N : ℕ} {t i j : ℤ}

theorem Reads.adjacent (hr : Reads x S w) (hn : (system B).Near x H t i j) :
    ∀ᶠ n in atTop, Angles.Close H (col S w n t) (cut S w n i j) := by
  obtain ⟨a,ha,hs⟩ := hn
  filter_upwards [hr.cut_eq hs,hr.col_diff (t+a) t] with n he hd
  have := mem_Icc.mp ha
  rw [he]
  exact ⟨by omega,by omega⟩

theorem Reads.lists (hr : Reads x S w) (N H : ℕ) (t : ℤ) :
    ∀ᶠ n in atTop, (system B).Lists x N H (bead S w n) t
      (palette (S n).points H (col S w n t)) := by
  unfold Flow.Lists
  refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => ?_
  by_cases hn : (system B).Near x H t i j
  · filter_upwards [hr.adjacent hn,hr.mem i,hr.mem j,hr.ne hn.ne] with n hc hi hj he _
    have h : Wiring.Edge (S n).points (cut S w n i j) (bead S w n i) (bead S w n j) :=
      ⟨hi,hj,he,rfl⟩
    unfold Angles.Close at hc
    exact mem_image.mpr ⟨_,mem_Icc.mpr ⟨by omega,hc.2⟩,h.tilt_eq⟩
  exact Eventually.of_forall fun _ h => (hn h).elim

theorem Reads.remote (hr : Reads x S w) (he : (system B).Separated x)
    (hn : i ≠ j) (hs : (system B).speed x i = (system B).speed x j) (t : ℤ) (R : ℕ) :
    ∀ᶠ n in atTop, ¬Angles.Close R (col S w n t) (cut S w n i j) := by
  have hgap := hr.escapes hn fun a ha => he a i j ha hs
  filter_upwards [hgap.eventually (eventually_gt_atTop (t.natAbs+R)),hr.col_diff t 0]
    with n h₁ h₂
  unfold indexGap at h₁
  unfold Angles.Close
  omega

end Drawing

end Directions.BandGap.Lift.Rank.Wild
