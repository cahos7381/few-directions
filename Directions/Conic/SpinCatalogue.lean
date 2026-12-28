module

public import Directions.Conic.SpinChoose

/-!
# Exact spectrum of four parameters in the strict range
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}
variable {σ : ℂ → ℕ}

def Allowed (n m j h : ℕ) :=
  n≤m ∧ Even j ∧ 2≤j ∧
    ((h=m ∧ j+2*n≤2*m+2) ∨
      (j=2 ∧ 2*n≤h+2 ∧ (m+3=2*n ∨ (m+4=2*n ∧ Even n ∧ Even h))))

theorem needed (hn : 5≤P.card) (hs : Set.InjOn Complex.re ↑P) (he : ExactOrder P h)
    (hm : (lines P).card+vacancies P i<2*P.card) :
    Allowed P.card (lines P).card (vacancies P i) h := by
  have hP : Regular P := ⟨(he.fits.ellipse he.1).general,hs⟩
  have hv := vacancies_lower hP (by omega) i
  obtain ⟨j,hj⟩ := even_steps hP i
  obtain ⟨k,hk⟩ := even_steps hP (i+1)
  have hh : Even (vacancies P i) := by
    rw [Nat.even_iff,vacancies]
    omega
  obtain ⟨hc,hl,heq|⟨heq,hc'⟩⟩ := category_of_small hs hn he hm
  · have hf := he.fits
    rw [heq] at hf
    exact ⟨hc,hh,hv,.inl ⟨heq,vacancies_upper hP hn hf hm⟩⟩
  have ht : vacancies P i=2 := by
    rw [Nat.even_iff] at hh
    rcases hc' with h|h <;> omega
  exact ⟨hc,hh,hv,.inr ⟨ht,heq,hc'⟩⟩

theorem sufficient (hn : 5≤n) (hm : m+j<2*n) (ha : Allowed n m j h) :
    Realized n m j h := by
  rcases ha with ⟨hl,he,hj,⟨rfl,hc⟩|⟨rfl,hc,ht⟩⟩
  · obtain ⟨k,hk⟩ := he
    rw [show j=2*(k-1+1) by omega]
    exact realized_polygon hn hl (by omega) (by omega)
  exact small_realized hn ⟨hl,by omega,.inr ⟨hc,ht⟩⟩

end Turn

end Directions
