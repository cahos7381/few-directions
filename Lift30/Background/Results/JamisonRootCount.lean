module

public import Lift30.Background.Supports.RootLatticesAffine

/-!
# Exact numbers and weight descriptions of the sublattice tilings
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Shell
variable {d : ℕ}

theorem jamison_root_count (h : 0<d) :
    (subtiles d).Finite ∧ (subtiles d).ncard=Shell.total d ∧
    (affineTilers d).Finite ∧ (affineTilers d).ncard=Shell.total d*(1+2*d*(d-1)) :=
  ⟨(Shell.census h).1,(Shell.census h).2,Shell.affine_count h⟩

theorem jamison_root_weights :
    (∀ L : AddSubgroup (Grid 2), Tiling L ↔ ∃ a∈rows2, L=Shell.lattice (weigh2 a)) ∧
    (∀ L : AddSubgroup (Grid 3), Tiling L ↔ ∃ a∈rows3, L=Shell.lattice (weigh3 a)) ∧
    (∀ L : AddSubgroup (Grid 4), Tiling L ↔ ∃ u : Index4, L=Shell.lattice (weigh4 u)) :=
  ⟨fun _ => tiling2,fun _ => tiling3,fun _ => tiling4⟩

end Directions
