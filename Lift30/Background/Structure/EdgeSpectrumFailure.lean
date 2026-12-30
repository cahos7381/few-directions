module

public import Lift30.Background.Structure.EdgeSpectrumMatch

/-!
# Exceptions even when no finite enclosing polygon is assumed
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


def outside (n j : ℕ) :=
  j=2 ∨ (j=4 ∧ (Even n ∨ n%6=1)) ∨ (6≤j ∧ Even j ∧ 2*j≤n ∧ j∣n)

theorem exception_needed (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) (hu : (lines P).card+vacancies P i=2*P.card)
    (hf : ¬FitsOrder P (lines P).card) : outside P.card (vacancies P i) := by
  have hp : Regular P := ⟨he.general,hx⟩
  have hv := vacancies_lower hp (by omega) i
  obtain ⟨k,hk⟩ := even_vacancies hp i
  by_cases hj : vacancies P i=2
  · exact .inl hj
  by_cases hj' : vacancies P i=4
  · refine .inr (.inl ⟨hj',?_⟩)
    rcases Nat.even_or_odd P.card with h|h
    · exact .inl h
    exact .inr (odd_close hn he h hx (by omega) hj'.le hf).2.1
  obtain ⟨hh,k',hk',hc,-⟩ := Petals.equality hn he hx (by omega) hf hi hu
  exact .inr (.inr ⟨by omega,hh,(Nat.mul_le_mul_right _ hk').trans hc.ge,
    ⟨k',by rw [hc,mul_comm]⟩⟩)

theorem exception_order (hn : 5≤n) (hu : m+j=2*n) (h : outside n j) :
    ∃ N, m<N ∧ N≤2*n ∧ Realized n m j N := by
  have hh : Even (2*n) := ⟨n,by omega⟩
  rcases h with rfl|⟨rfl,he|ho⟩|⟨hj,he,ht,hd⟩
  · rw [show m=2*n-2 by omega]
    by_cases hn' : n=5
    · exact ⟨9,by omega,by omega,order_witness (.inl ⟨hn',by omega⟩)⟩
    rcases Nat.even_or_odd n with h|h
    · exact ⟨2*n,by omega,le_rfl,order_witness
        (.inr ⟨by omega,.inr ⟨by omega,.inl ⟨h,hh⟩⟩⟩)⟩
    exact ⟨2*n-1,by omega,by omega,order_witness
      (.inr ⟨by omega,.inr ⟨by omega,.inr ⟨h,.inl (by omega)⟩⟩⟩)⟩
  · rw [show m=2*n-4 by omega]
    exact ⟨2*n-2,by omega,by omega,
      four_witness hn (.inl ⟨he,by omega,⟨n-1,by omega⟩⟩)⟩
  · rw [show m=2*n-4 by omega]
    exact ⟨2*n-2,by omega,by omega,four_close hn (by omega)⟩
  exact ⟨2*n,by omega,le_rfl,high_build hn hu hj
    ⟨he,.inr ⟨by omega,ht,hd,dvd_mul_of_dvd_right hd _⟩⟩⟩

end Turn.Threshold

end Directions
