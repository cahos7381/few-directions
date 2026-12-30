/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketProbes

/-!
# Negligible loss for the simultaneous probes and shifts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands

variable {P : Flow Ω} {ω : Ω} {N R M T L J l : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}

theorem RayPlot.blind_bound (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hd : P.Travelling ω) (A B : Finset ℝ) (L T R M l : ℕ) :
    (P.blind ω A B L N T R M l).card ≤ ((Tail.axis N).card*(P.ghost ω B N).card +
      (Tail.axis N).card*(P.lonely ω B N R l).card + (P.flaws ω A B L N T R M).card) *
      (A.card*(2*L+1)) := by
  apply (hp.extend_bound he hd _ _ _).trans
  apply Nat.mul_le_mul_right
  apply (card_union_le ..).trans
  rw [card_product,←mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_union_le ..)) le_rfl

theorem rough_arith {X Y Z U F p q E : ℕ} (h₁ : 9*q*X < T^2)
    (h₂ : 9*q*(p+1)*Y < T^2) (h₃ : 9*q*(p+1)*Z < T^2)
    (h₄ : 9*q*(p+1)*F < T^2) (h₅ : U ≤ (Y+Z+F)*p) (h₆ : E ≤ 2*X+F+2*U) :
    q*E < T^2 := by
  linarith only [h₁,h₂,h₃,h₄,Nat.mul_le_mul_left q h₅,Nat.mul_le_mul_left q h₆,
    Nat.zero_le (q*Y),Nat.zero_le (q*Z),Nat.zero_le (q*F),Nat.zero_le (T^2)]

theorem axis_small {a C q : ℕ} (ht : 0<T) (ha : q*(2*C+1)*a < T) :
    q*((Tail.axis (C*T)).card*a) < T^2 := by
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (axis_lin C ht))).trans_lt
  rw [show q*((2*C+1)*T*a)=q*(2*C+1)*a*T by ring,sq]
  exact Nat.mul_lt_mul_of_pos_right ha ht

theorem FiniteSpeeds.rough_small (hp : P.FiniteSpeeds ω) (hd : P.Travelling ω)
    (hs : P.Single ω) (he : P.Separated ω) (L C l q : ℕ) (hc : 0<C) :
    ∀ᶠ R : ℕ in atTop, ∃ M : ℕ, ∀ᶠ T : ℕ in atTop, ∀ {Q D : ℤ → ℂ} {G : Set ℂ} {J : ℕ},
      P.RayPlot ω J (C*T) Q D G → q*(P.rough ω L (C*T) T R M l).card < T^2 := by
  obtain ⟨A,hA⟩ := hp.ghost_small hc (9*q*(2*C+1))
  let p := A.card*(2*L+1)
  let b := 9*q*(p+1)
  obtain ⟨B,hB⟩ := hp.ghost_small hc (b*(2*C+1))
  filter_upwards [lonely_small P ω B C l (b*(2*C+1)) hc] with R hr
  obtain ⟨M,_,hM⟩ := few_faults (hd.between_rows hs he) hs.agree (A ∪ B) R C L b
  refine ⟨M+L,?_⟩
  filter_upwards [hA,hB,hr,hM,eventually_gt_atTop 0] with T ha hb hz hm ht Q D G J hQ
  exact rough_arith (axis_small ht ha) (axis_small ht hb) (axis_small ht hz)
    hm (hQ.blind_bound he hd A B L T R M l) (rough_bound hd hs he A B L (C*T) T R M l)

end Flow

end Directions.BandGap.Lift.Rank.Wild
