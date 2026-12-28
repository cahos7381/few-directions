module

public import Directions.Conic.CompassReturn

/-!
# Exact angular parameters of all exceptional affine classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Turn Turn.Shapes Phase
open Real (pi)
variable {P : Finset ℂ} {n : ℕ} {g : ℂ}

/-- Write θ for the absolute value of the principal argument of g.
A single run works in precisely the two indicated open windows. -/
theorem jamison_single_angles (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    (∃ F : PlaneMap, Set.InjOn Complex.re ↑((arc g n).image F) ∧
      vacancies ((arc g n).image F) 0=2) ↔
    ((n-1:ℕ):ℝ)*|g.arg|<2*pi ∨ ((n-1-n%2:ℕ):ℝ)*(pi-|g.arg|)<pi :=
  (jamison_pair_first (single_unit hg) (by rw [hd.card (unit_ne hg) (by omega)];omega)).symm.trans
    (run_window hn hg hd)

/-- The step of a paired run is only defined up to inversion and sign. -/
theorem jamison_double_angles (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    (∃ F : PlaneMap, Set.InjOn Complex.re ↑((doubleArc g n).image F) ∧
      vacancies ((doubleArc g n).image F) 0=2) ↔
    (((n+1)/2-1:ℕ):ℝ)*Real.arccos |g.re|<pi :=
  (jamison_pair_first (show UnitSet (doubleArc g n) from paired_unit hg)
    (by rw [double_size hn hg hd];omega)).symm.trans (double_window hn hg hd)

/-- No slope ordering or adjacency assumption is needed as input.
The right hand side uses only the points, the affine normal form and its step. -/
theorem jamison_angular_classification (hn : 5≤P.card) :
    (OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧
      ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧
        (lines P).card+vacancies (P.image F) i<2*P.card) ↔
    ((∃ (F : PlaneMap) (g : ℂ), ‖g‖=1 ∧ Distinct g (2*P.card-2) ∧
        SingleWindow P.card g ∧ P.image F=arc g P.card) ∨
     (∃ (F : PlaneMap) (g : ℂ), ‖g‖=1 ∧ Distinct (g^2) (P.card-1) ∧
        DoubleWindow P.card g ∧ P.image F=doubleArc g P.card)) :=
  ⟨Exceptional.allowed hn,Allowed.exceptional hn⟩

theorem jamison_angular_first (hn : 5≤P.card) (h : Exceptional P) :
    ∃ F : PlaneMap, Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) 0=2 :=
  ((h.allowed hn).output hn).2.2.2

end Directions
