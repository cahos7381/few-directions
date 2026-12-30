module

public import Directions.Conic.PencilSharp

/-!
# Many parallel homotheties as a necessary condition for a counterexample
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open ViewPencils

/-- For almost all ordered pairs there are many distinct images of the first vertex. -/
theorem jamison_motion_images {Q : ℕ} (hq : 0 < Q) :
    ∃ C N : ℕ, 0 < C ∧ ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬Jet.fits P → ∀ H : ℕ, C*H^5 ≤ P.card →
        Q * (ViewPencils.sparse P H).card < P.card^2 :=
  sharp_abundant hq

theorem jamison_necessary_motion :
    ∃ B N : ℕ, 0 < B ∧ ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬Jet.fits P →
        ∃ s : ℝ, s≠0 ∧ ∃ m : ℂ, (s≠1 ∨ m≠0) ∧
           P.card < B*(P.filter fun p => m+s•p∈P).card^5 :=
  necessary_motion

end Directions
