module

public import Addenda.Configurations.ResidueTestExact

/-!
# Decision procedures on the integers for order and vacancy spectra
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Residue

theorem jamison_residue_exact (hn : 5≤n) :
    checkOrder n m k N=true ↔ Realized n m k N := test_order hn

theorem jamison_residue_any (hn : 5≤n) :
    checkSome n m k=true ↔ Copy.asks n m k := test_some hn

theorem jamison_residue_false (hn : 5≤n) :
    checkSome n m k=false ↔ ∀ (P : Finset ℂ) (i : ℕ),P.card=n →
      OnEllipse P → Set.InjOn Complex.re ↑P → (lines P).card=m →
      i+1<m → vacancies P i≠k := by
  rw [←Bool.not_eq_true,test_some hn,Copy.asks]
  push Not
  rfl

end Directions
