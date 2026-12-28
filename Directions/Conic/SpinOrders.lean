module

public import Directions.Conic.SpinSymmetric

/-!
# All finite minimum orders at more covered endpoints than directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

def Category (n m h : ℕ) :=
  n≤m ∧ m+3≤2*n ∧ (h=m ∨
    2*n≤h+2 ∧ (m+3=2*n ∨ m+4=2*n ∧ Even n ∧ Even h))

theorem category_of_small (hs : Set.InjOn Complex.re ↑P)
    (hn : 5≤P.card) (he : ExactOrder P h)
    (hu : (lines P).card+vacancies P i<2*P.card) :
    Category P.card (lines P).card h := by
  have ho := he.fits.ellipse he.1
  have hg : Regular P := ⟨ho.general,hs⟩
  have hv := vacancies_lower hg (by omega) i
  have hb := n_lower hg (by omega)
  have hm := he.fits.count he.1
  refine ⟨hb,by omega,?_⟩
  by_cases hh : h=(lines P).card
  · exact .inl hh
  have hno : ¬FitsOrder P (lines P).card :=
    fun hF => hh (le_antisymm (he.min (by omega) hF) hm)
  have hl : 2*P.card≤h+2 := by
    by_contra! ht
    obtain ⟨F,hF⟩ := he.fits
    exact hh (dense_polygon he.1 ht hF).2.1.symm
  obtain ⟨-,hc|⟨hc,hp,c,-,hq⟩⟩ := jamison_neighbors_cases ho hs hu hno
  · exact .inr ⟨hl,.inl hc⟩
  exact .inr ⟨hl,.inr ⟨hc,hp,he.fits.even he.1 hn hq⟩⟩

theorem small_realized (hn : 5≤n) (hc : Category n m h) : Realized n m 2 h := by
  rcases hc with ⟨hm,hl,rfl|⟨hh,he|⟨he,h₁,h₂⟩⟩⟩
  · simpa [min_eq_right (by omega : h≤2*n-3)] using one_run hn hm
  · have ht := one_run hn (show n≤h by omega)
    rwa [show min (2*n-3) h=m by omega] at ht
  have ht := two_runs hn (by omega : 2*n-2≤h) h₁ h₂
  rwa [show 2*n-4=m by omega] at ht

end Turn

end Directions
