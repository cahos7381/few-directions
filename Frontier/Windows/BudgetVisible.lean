/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRare
public import Frontier.Flows.DuoPatch

/-!
# Quadratic control of the number of observed ordered pairs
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

def visible (X : Finset ℂ) (E : Finset (ℂ × ℂ)) (N : ℕ) (v : Tail.Window) :=
  (E ×ˢ offsets N).filter fun d => center X d = v

def budget (P : ℕ → Finset ℂ) (E : ℕ → Finset (ℂ × ℂ)) (C q T n : ℕ) (v : Tail.Window) : Prop :=
  q*(visible (P n) (E n) ((C+1)*T) v).card < T^2

theorem visible_sum (X : Finset ℂ) (E : Finset (ℂ × ℂ)) (N : ℕ) (A : Finset Tail.Window) :
    ∑ v ∈ A, (visible X E N v).card ≤ E.card * (2*N+1)^2 := by
  unfold visible
  rw [sum_card_fiberwise_eq_card_filter]
  apply (card_filter_le _ _).trans
  change #(E ×ˢ (Tail.axis N ×ˢ Tail.axis N)) ≤ _
  simp [card_product,sq]

theorem over_budget (P : ℕ → Finset ℂ) (E : ℕ → Finset (ℂ × ℂ)) (C q n : ℕ) {T : ℕ}
    (hT : 0 < T) :
    #{v ∈ box (P n) | ¬budget P E C q T n v} ≤ q*(E n).card * (2*C+3)^2 := by
  let A := {v ∈ box (P n) | ¬budget P E C q T n v}
  have hf : A.card * T^2 ≤ ∑ v ∈ A, q*(visible (P n) (E n) ((C+1)*T) v).card := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v hv
    exact le_of_not_gt (mem_filter.mp hv).2
  rw [←mul_sum] at hf
  have ht : 2*((C+1)*T)+1 ≤ (2*C+3)*T := by nlinarith
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) hT)
  apply (hf.trans (Nat.mul_le_mul_left _ (visible_sum _ _ _ _))).trans
  rw [mul_assoc,mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

def sparse_at (P : ℕ → Finset ℂ) (E : ℕ → Finset (ℂ × ℂ)) (r : ℕ) : Prop :=
  ∀ᶠ n in atTop, r * (E n).card ≤ (P n).card^2

theorem Boards.price (h : Boards P B) (C q p : ℕ) :
    ∃ r : ℕ, ∀ E, sparse_at P E r → ∀ T : ℕ, 0 < T → ∀ᶠ n in atTop,
      p * #{v ∈ box (P n) | ¬budget P E C q T n v} ≤ (box (P n)).card := by
  obtain ⟨b,hb,hA⟩ := h.area
  refine ⟨b*p*q*(2*C+3)^2, fun E hE T hT => ?_⟩
  filter_upwards [hE] with n hn
  apply Nat.le_of_mul_le_mul_left _ hb
  apply (Nat.mul_le_mul_left b (Nat.mul_le_mul_left p (over_budget P E C q n hT))).trans
  convert hn.trans (hA n) using 1
  ring

end Drawing

end Directions.BandGap.Lift.Rank.Wild
