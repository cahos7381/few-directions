module

public import Addenda.Configurations.MissedCheck

/-!
# A finite certificate for every exception to the predicted regular polygon order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Missed
theorem jamison_exceptional_sweep (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hn : 5≤P.card) (hf : ¬FitsOrder P (lines P).card) :
    ∃ N : ℕ,(lines P).card<N ∧ N≤(P.card+1)*2^P.card ∧
      ∃ G D,Copy.Trace P G D ∧ ExactOrder (P.image G) N := by
  simpa [AngleGrid.ceilingSize] using exceptional he hx hn hf

theorem jamison_bounded_exception (hn : 5≤n) :
    outside n m k ↔ ∃ N,m<N ∧ N≤(n+1)*2^n ∧ Realized n m k N := by
  simpa [AngleGrid.ceilingSize] using bounded (m:=m) (k:=k) hn

theorem jamison_residue_exception (hn : 5≤n) :
    checkOutside n m k=true ↔ outside n m k := test_outside hn

end Directions
