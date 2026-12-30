module

public import Lift30.Background.Rigidity.ShellPeriodReduction

/-!
# Every tiling by a checkerboard root shell has an explicit period sublattice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Shell Shell.Flow

theorem jamison_root_periods (hr : 2≤r) {C : Set (Grid r)} (hc : Shell.fills C)
    (x : Grid r) {v : Grid r} (hv : v∈evenGrid r) :
    x+(if r=3 then 13 else 5 : ℕ) • v∈C ↔ x∈C :=
  translate_add hr hc x hv

theorem jamison_root_finite (hr : 2≤r) :
    (Flow.solutions r).Finite ∧
    Set.BijOn Flow.pull (finiteModels r (if r=3 then 13 else 5)) (Flow.solutions r) :=
  ⟨finite_solutions hr,finite_correspondence hr⟩

theorem jamison_shell_period {G : Type*} [CommGroup G] [DecidableEq G] {V : Finset G}
    {f : G → ℤ} (s : ShellSet V) (t : Perfect (restricted V) f) (x : G) {z : G}
    (hz : z∈restricted V) : f (x/z^5)=f x :=
  period_root s t x hz

end Directions
