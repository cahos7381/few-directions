module

public import Lift30.Background.Structure.EdgeSpectrumFailure

/-!
# Every obstruction has a finite witness of least order at most twice its cardinality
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


def obstructs (n m j : ℕ) :=
  (m+j<2*n ∧ j=2 ∧ (m+3=2*n ∨ m+4=2*n ∧ Even n)) ∨
    (m+j=2*n ∧ outside n j)

theorem obstruction_needed (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) (hu : (lines P).card+vacancies P i≤2*P.card)
    (hf : ¬FitsOrder P (lines P).card) :
    obstructs P.card (lines P).card (vacancies P i) := by
  rcases hu.lt_or_eq with h|h
  · exact .inl ⟨h,(jamison_neighbors_failure_iff hn h).mp ⟨P,i,rfl,he,hx,rfl,rfl,hf⟩⟩
  exact .inr ⟨h,exception_needed hn he hx hi h hf⟩

theorem obstruction_witness (hn : 5≤n) (h : obstructs n m j) :
    ∃ N, m<N ∧ N≤2*n ∧ Realized n m j N := by
  rcases h with ⟨hl,rfl,ho⟩|⟨hu,ho⟩
  · refine ⟨2*n-2,by omega,by omega,sufficient hn hl ?_⟩
    have hm : n≤m := by rcases ho with h|⟨h,-⟩ <;> omega
    refine ⟨hm,by decide,le_rfl,.inr ⟨rfl,by omega,?_⟩⟩
    exact ho.imp_right fun ⟨h,he⟩ => ⟨h,he,n-1,by omega⟩
  exact exception_order hn hu ho

theorem first_regular (hn : 5≤n) (h : Realized n m j N) : n≤m := by
  obtain ⟨P,rfl,he,hx,rfl,-⟩ := h
  exact n_lower ⟨he.general,hx⟩ (by omega)

theorem high_least (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) (hu : (lines P).card+vacancies P i=2*P.card)
    (hj : 6≤vacancies P i) (ho : ExactOrder P N) (hf : (lines P).card<N) :
    2*P.card≤N := by
  obtain ⟨-,h|⟨-,_,hd,hN⟩⟩ := high_needed hn hx hi hu hj ho
  · exact (hf.ne h.1.symm).elim
  have hl := dvd_mul_of_dvd_right hd 2
  rw [←hu] at hl
  have hm := (Nat.dvd_add_right (dvd_refl (vacancies P i))).mp (by rwa [add_comm])
  have hh := Nat.le_of_dvd (by omega : 0<N-(lines P).card) (Nat.dvd_sub hN hm)
  omega

end Turn.Threshold

end Directions
