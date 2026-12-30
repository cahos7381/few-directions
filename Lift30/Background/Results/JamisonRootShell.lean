module

public import Lift30.Background.Supports.RootTileExamples

/-!
# Subgroup tilings of the even coordinate lattice by the root shell and center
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

theorem jamison_root_shell (h : 0<d) :
    (∃ L : AddSubgroup (Fin d → ℤ), L≤evenGrid d ∧
      ∀ v∈evenGrid d, ∃! a, a∈L ∧ v-a∈Shell.tile d) ↔ d≤4 := by
  simp_rw [←tiling_iff]
  exact Shell.spectrum h

theorem jamison_root_tile (h : 0<d) (v : Fin d → ℤ) :
    v∈Shell.tile d ↔ v=0 ∨ ∃ (i j : Fin d) (b c : Bool), i≠j ∧ v=unitVec i b+unitVec j c :=
  tile_iff h

theorem jamison_root_four {L : AddSubgroup (Fin 4 → ℤ)} (ht : Tiling L) :
    (residues L).card=25 ∧ ∀ v∈evenGrid 4, (5:ℕ) • v∈L :=
  (ht.bound le_rfl).2

end Directions
