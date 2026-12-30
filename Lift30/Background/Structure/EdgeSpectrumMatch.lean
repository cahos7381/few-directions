module

public import Lift30.Background.Structure.EdgeSpectrumDense

/-!
# Resolving the boundary by the number of unpaired endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Threshold

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals


def edge (n m j N : ℕ) :=
  (j=2 ∧ allowedOrder n N) ∨ (j=4 ∧ fourOrders n N) ∨ (6≤j ∧ high n m j N)

theorem edge_needed (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) (hu : (lines P).card+vacancies P i=2*P.card)
    (ho : ExactOrder P N) : edge P.card (lines P).card (vacancies P i) N := by
  have hp : Regular P := ⟨(ho.fits.ellipse ho.1).general,hx⟩
  have hv := vacancies_lower hp (by omega) i
  obtain ⟨k,hk⟩ := even_vacancies hp i
  by_cases hj : vacancies P i=2
  · exact .inl ⟨hj,order_needed hn hx (by omega) hj ho⟩
  by_cases hf : vacancies P i=4
  · exact .inr (.inl ⟨hf,four_required hn hx (by omega) hf ho⟩)
  exact .inr (.inr ⟨by omega,high_needed hn hx hi hu (by omega) ho⟩)

theorem edge_build (hn : 5≤n) (hu : m+j=2*n) (he : edge n m j N) :
    Realized n m j N := by
  rcases he with ⟨rfl,h⟩|⟨rfl,h⟩|⟨hj,h⟩
  · rw [show m=2*n-2 by omega];exact order_witness h
  · rw [show m=2*n-4 by omega];exact four_witness hn h
  exact high_build hn hu hj h

def numerical (n m j N : ℕ) :=
  (m+j<2*n ∧ Turn.Allowed n m j N) ∨ (m+j=2*n ∧ edge n m j N)

theorem needed (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) (hu : (lines P).card+vacancies P i≤2*P.card)
    (ho : ExactOrder P N) : numerical P.card (lines P).card (vacancies P i) N := by
  rcases hu.lt_or_eq with h|h
  · exact .inl ⟨h,Turn.needed hn hx ho h⟩
  exact .inr ⟨h,edge_needed hn hx hi h ho⟩

theorem build (hn : 5≤n) (h : numerical n m j N) : Realized n m j N := by
  rcases h with ⟨hl,ha⟩|⟨he,hb⟩
  · exact sufficient hn hl ha
  exact edge_build hn he hb

end Turn.Threshold

end Directions
