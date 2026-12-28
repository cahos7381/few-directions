module

public import Directions.Reduction.BladeChange

/-!
# Linear equations for the conic obstruction and exact completion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Blade

theorem jamison_linear_conic (hg : General P) (hn : 3 ≤ P.card) :
    OnConic P ↔ ∃ U V : ℂ → ℝ, (∃ x ∈ P, U x ≠ 0 ∨ V x ≠ 0) ∧
      ∀ x ∈ P, ∀ y ∈ P, (x.re-y.re)*(U x+U y)+(x.im-y.im)*(V x+V y) = 0 :=
  (Blade.test hg hn).symm

theorem jamison_linear_criterion (hg : General P) (hn : 5 ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    fits P ↔ Blade.Kernel P :=
  (jamison_strict_conic hg hn hm).trans (Blade.test hg (by omega)).symm

theorem jamison_equal_five (hg : General P) (hn : 5 ≤ P.card)
    (hm : (lines P).card ≤ P.card) : fits P :=
  Blade.equal hg hn hm

theorem jamison_five_completion {A : Finset ℂ} (hc : Jet.complete P A) (hn : 5 ≤ P.card)
    (hm : (lines P).card+2 < 2*P.card) :
    fits P ↔ A.card=(lines P).card :=
  Blade.full_iff hc hn hm

theorem jamison_five_reduction (hn : 5 ≤ n) : rigid_above n ↔ add_above n :=
  Blade.reduction hn

end Directions
