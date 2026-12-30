/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.BudgetTraces
public import Frontier.Flows.DuoGoal

/-!
# Removal of the marked exception on a subsequence of scales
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

def DuoWindows (h : Boards P B) (x : State B) : Prop :=
  ∀ C q : ℕ, ∃ H : ℕ, ∃ᶠ T in atTop,
    ∃ (p : ℕ → ℕ) (w : ℕ → Tail.Window), Reads x (sheet h ∘ p) w ∧
      Tendsto p atTop atTop ∧ (∀ i, w i ∈ box (P (p i))) ∧
        ∀ᶠ i in atTop, q*(missingDuo x (bead (sheet h ∘ p) w i)
          ((C+1)*T) T H).card < T^2

theorem TraceWindows.duos (ht : TraceWindows h x) (hd : Duos x) : DuoWindows h x := by
  intro C q
  obtain ⟨k,H,hk,hH⟩ := hd C (2*q)
  obtain ⟨t,ht⟩ := ht k hk C (2*q)
  refine ⟨H,(ht.and_eventually (hH t)).mono fun T hT => ?_⟩
  obtain ⟨⟨p,w,hr,hp,hw,ha⟩,hb⟩ := hT
  refine ⟨p,w,hr,hp,hw,?_⟩
  filter_upwards [ha,hb hr] with i hi hj
  have hj' : 2*q*((system B).skipped x (bead (sheet h ∘ p) w i)
      (P (p i)) ((C+1)*T) T H k t).card < T^2 := hj
  have hm := missingDuo_le x (bead (sheet h ∘ p) w i) (P (p i)) ((C+1)*T) T H k t
  linarith only [hi,hj',Nat.mul_le_mul_left (2*q) hm]

theorem Weak.duo_windows (e : Weak h φ ν) (hm : ThinTraces P) :
    ∀ᵐ x ∂(ν : Measure (State B)), Duos x → DuoWindows h x := by
  exact (e.trace_windows hm).mono fun _ ht => ht.duos

end Drawing

end Directions.BandGap.Lift.Rank.Wild
