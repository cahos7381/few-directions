module

public import Lift30.Background.Rigidity.ShellProjectionAll

/-!
# Complete classification of arbitrary translation tilings of the root shell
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

theorem jamison_root_classification (hr : 0<r) {C : Set (Grid r)} :
    Shell.fills C ↔ ∃ L : AddSubgroup (Grid r), Shell.Tiling L ∧
      ∃ a∈evenGrid r, C=Shell.shifted L a := by
  constructor
  · intro hc
    obtain ⟨-,L,a,he⟩ := all_affine hr hc
    obtain ⟨ht,ha⟩ := Shell.shift_fills.mp (he ▸ hc)
    exact ⟨L,ht,a,ha,he⟩
  rintro ⟨L,ht,a,ha,rfl⟩
  exact Shell.shift_fills.mpr ⟨ht,ha⟩

theorem jamison_root_complete_count (hr : 0<r) :
    (Flow.solutions r).Finite ∧ (Flow.solutions r).ncard=
      if r=1 then 1 else if r=2 then 10 else if r=3 then 104 else if r=4 then 300 else 0 :=
  full_census hr

theorem jamison_root_thirteen {D : Set (Space 3 13)} (hc : Flow.covers D) :
    ∃ a∈rows3, ∃ u, D={x | x 0+a.1*x 1+a.2*x 2=u} := plane_list hc

end Directions
