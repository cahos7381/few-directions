module

public import Directions.Conic.RimSpectrumUniform

/-!
# Equality and the first failure by residue class under the principal conic criterion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open RimSpectrum Wiring.Sectors

/-- The two explicit families imply general position and the principal conic condition. -/
theorem jamison_two_exceptions (hn : 2000≤P.card) (hm : 5*m≤8*P.card) :
    (General P ∧ Chief P 2 ∧ (lines P).card=m ∧ ¬fits P) ↔
    ∃ h, m=3*h ∧ (Circular P h ∨ Central P h) :=
  RimSpectrum.classification hn hm

theorem jamison_sharp_equality (hn : 2000≤P.card) :
    (General P ∧ Chief P 2 ∧ 2*(lines P).card+3=3*P.card ∧ ¬fits P) ↔
    ∃ h, Odd h ∧ P.card=2*h+1 ∧ affineClass P=affineClass (model h) :=
  equality hn

theorem jamison_obstruction_counts (hn : 2000≤n) (hm : 5*m≤8*n) :
    (∃ P : Finset ℂ, P.card=n ∧ General P ∧ Chief P 2 ∧ (lines P).card=m ∧ ¬fits P) ↔
      3∣m ∧ 3*(2*(n/4)+min 1 (n%4))≤m :=
  RimSpectrum.spectrum hn hm

theorem jamison_first_conic_failure (hn : 2000≤n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card=n ∧ General P ∧ Chief P 2 ∧
      (lines P).card=m ∧ ¬fits P} (3*(2*(n/4)+min 1 (n%4))) :=
  first_minimum hn

/-- This direction is unconditional and applies to every sufficiently large size. -/
theorem jamison_first_examples (hn : 2000≤n) :
    ∃ P : Finset ℂ, P.card=n ∧ General P ∧
      (lines P).card=3*(2*(n/4)+min 1 (n%4)) ∧ ¬fits P :=
  first_example hn

/-- The still open formal step is to exclude Escape. -/
theorem jamison_uniform_reduction :
    ¬Escape ↔ ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, Conclusions η N := by
  refine ⟨uniform_of_no_escape,?_⟩
  rintro ⟨η,hη,N,hu⟩
  exact no_escape_of_uniform hη hu

theorem jamison_sharp_of_no_escape (h : ¬Escape) : ∃ N : ℕ, rigid_above N := by
  obtain ⟨_,_,N,hu⟩ := uniform_of_no_escape h
  exact ⟨N,hu.sharp⟩

end Directions
