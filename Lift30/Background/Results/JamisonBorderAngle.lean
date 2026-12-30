module

public import Lift30.Background.Structure.BorderAngleClasses

/-!
# The exact angular classification at m plus two equal to twice the number of points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Margin
open Real (pi)

/-- The angular inequality for the distinguished pair in a shifted representative. -/
theorem jamison_shift_pair (hq : 3≤k) (hg : ‖g‖=1) (hd : Distinct (g^2) (2*k)) :
    Near (products (staggered g k)) (-(g^k)) (-(g^k)*g) ↔ (k:ℝ)*|g.arg|<pi :=
  even_window hg hq hd

/-- The distinguished pair straddles a label in the punctured representative.
For the pair to be adjacent the complementary arc must be empty. -/
theorem jamison_missing_pair (hq : 3≤k) (hg : ‖g‖=1) (hd : Distinct g (4*k+1)) :
    Near (products (punctured g k)) (g^(2*k+3)) (g^(2*k+1)) ↔
      ((2*k+1:ℕ):ℝ)*(pi-|g.arg|)<pi := odd_window hg hq hd

/-- Existence of a two-vacancy pair anywhere is equivalent to the existence
of an affine representative in one of the two open angular windows. -/
theorem jamison_border_angles (hn : 6≤P.card) :
    (OnEllipse P ∧ (lines P).card+2=2*P.card ∧ ¬FitsOrder P (lines P).card ∧
      ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) i=2) ↔
    (∃ (F : PlaneMap) (g : ℂ) (q : ℕ), P.card=2*q ∧ ‖g‖=1 ∧
      Distinct (g^2) (2*q) ∧ (q:ℝ)*|g.arg|<pi ∧ P.image F=staggered g q) ∨
    (∃ (F : PlaneMap) (w : ℂ) (q : ℕ), P.card=2*q+1 ∧ ‖w‖=1 ∧
      Distinct w (4*q+1) ∧ ((2*q+1:ℕ):ℝ)*(pi-|w.arg|)<pi ∧ P.image F=punctured w q) :=
  ⟨fun h => Boundary.windows h hn,fun h => Windows.boundary h hn⟩

/-- A single affine change realizes the pair in the first two slope positions. -/
theorem jamison_border_initial (hn : 6≤P.card) (h : Boundary P) :
    ∃ F : PlaneMap, Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) 0=2 :=
  ((h.windows hn).first hn).2.2.2

end Directions
