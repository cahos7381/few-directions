module

public import Directions.Reduction.BranchEllipse
public import Directions.Conic.JetConsequences

/-!
# The three-halves threshold on conics from five points onwards
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


/-- Restricted doubling below the sharp threshold, including the last even case. -/
theorem jamison_strict_product {G : Type*} [CommGroup G] [DecidableEq G]
    {A : Finset G} (hsq : SquareBound G) (h1 : 1∈A) (hn : 5≤A.card)
    (hm : 2*(restricted A).card + 3 < 3*A.card) :
    IsFiniteSubgroup (A/A) ∧ A ⊆ A/A ∧ (A/A).card + 2 < 2*A.card ∧ restricted A = A/A :=
  Branch.strict_product hsq h1 (by omega) (by omega)

/-- No assumption on convexity. Both directions for all n ≥ 5. -/
theorem jamison_strict_conic (hg : General P) (hn : 5≤P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) : Jet.fits P ↔ OnConic P :=
  ⟨conic_of_fits (by omega), fun he => Branch.conic hg hn he (by omega)⟩

end Directions
