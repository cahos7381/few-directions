/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.PredictHinge
public import Frontier.Windows.BudgetBridge

/-!
# Jointly avoiding conic tags and a remote hidden direction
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

def totals (P : ℕ → Finset ℂ) (k H t n : ℕ) :=
  CapMarks.gpTagged (P n) k (Nat.unpair t).1 ∪ hinges (P n) H (Nat.unpair t).2

def ThinHinges (P : ℕ → Finset ℂ) : Prop :=
  ∀ H, tails P (fun R n => hinges (P n) H R)

theorem ThinHinges.totals (hh : ThinHinges P) (ht : ThinTraces P)
    (h : Boards P B) {k : ℕ} (hk : 0 < k) (H : ℕ) :
    tails P (Drawing.totals P k H) := by
  intro r
  obtain ⟨t,h₁⟩ := ht.tails h hk (2*r)
  obtain ⟨R,h₂⟩ := hh H (2*r)
  refine ⟨Nat.pair t R,?_⟩
  filter_upwards [h₁,h₂] with n ha hb
  rw [Drawing.totals,Nat.unpair_pair]
  apply (Nat.mul_le_mul_left r (card_union_le _ _)).trans
  linarith only [ha,hb]

variable {N T H k t : ℕ}

theorem Reads.exchanges_le (hr : Reads x S w) (hd : (system B).Travelling x)
    (he : (system B).Separated x) (N T H k t R : ℕ) :
    ∀ᶠ n in atTop, ((system B).exchanges x N T).card ≤
      ((system B).skipped x (bead S w n) (S n).points N T H k t).card +
        (observed x (bead S w n) (CapMarks.gpTagged (S n).points k t ∪
          hinges (S n).points H R) N T).card := by
  let F := system B
  have hh : ∀ᶠ n in atTop, ∀ p ∈ F.exchanges x N T, F.Duo x (bead S w n) N H p.1 p.2 →
      (bead S w n p.1,bead S w n p.2) ∈ hinges (S n).points H R := by
    refine (eventually_all_finset _).mpr fun p hp => ?_
    obtain ⟨hm,hv,_⟩ := mem_filter.mp hp
    exact hr.hinge hd he (mem_product.mp hm).1 (mem_product.mp hm).2 hv H R
  filter_upwards [hh] with n hn
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  rw [mem_union,Flow.skipped,observed,mem_filter,mem_filter,mem_union]
  have := hn p hp
  tauto

def Quiet (x : State B) : Prop := ∀ q : ℕ, ∃ᶠ T in atTop,
  q*((system B).exchanges x T T).card < T^2

theorem Weak.quiet (e : Weak h φ ν) (ht : ThinTraces P) (hh : ThinHinges P) :
    ∀ᵐ x ∂(ν : Measure (State B)), Duos x → Quiet x := by
  have hw := ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk =>
    ae_all_iff.mpr fun H => e.tail_windows (hh.totals ht h hk H (k:=k))
  filter_upwards [hw,e.typical] with x hx hd hu q
  obtain ⟨k,H,hk,hH⟩ := hu 0 (2*q)
  obtain ⟨s,hs⟩ := hx k hk H 0 (2*q)
  obtain ⟨t,R,hr⟩ : ∃ t R, Nat.unpair s = (t,R) := ⟨_,_,rfl⟩
  refine (hs.and_eventually (hH t)).mono fun T hT => ?_
  obtain ⟨⟨p,w,hp,_,hw⟩,hb⟩ := hT
  simp only [zero_add,one_mul] at hb hw
  obtain ⟨i,h₁,h₂,h₃⟩ := ((hb hp).and
    ((hp.observed_le hd.moves (le_refl T)).and
      (hp.exchanges_le hd.moves hd.separates T T H k t R))).exists
  let X := (sheet h ∘ p) i
  have hv : 2*q*(visible X.points (CapMarks.gpTagged X.points k t ∪ hinges X.points H R)
      T (w i)).card < T^2 := by
    have hl := (hw i).2
    simp only [budget,zero_add,one_mul,totals,hr] at hl
    exact hl
  have hi := lt_of_le_of_lt (Nat.mul_le_mul_left (2*q)
    (h₂ (CapMarks.gpTagged X.points k t ∪ hinges X.points H R))) hv
  linarith only [h₁,hi,Nat.mul_le_mul_left (2*q) h₃]

end Drawing

end Directions.BandGap.Lift.Rank.Wild
