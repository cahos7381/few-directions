module

public import Lift30.Background.Rigidity.ShellTilingParity

/-!
# All translation tilings by graph balls of radius one in the checkerboard lattice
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

theorem jamison_root_translations (hr : 0<r) :
    (∃ C : Set (Grid r), Shell.fills C) ↔ r≤4 := by
  constructor
  · rintro ⟨C,hc⟩
    by_contra! h
    exact (ne_of_gt h) (Flow.dimension h.le hc)
  intro hl
  obtain ⟨L,ht⟩ := (Shell.spectrum hr).mpr hl
  exact ⟨↑L,Shell.tiling_iff.mp ht⟩

theorem jamison_shell_tiling {G : Type*} [CommGroup G] [DecidableEq G] {V : Finset G}
    {f : G → ℤ} (s : ShellSet V) (t : Perfect (restricted V) f) :
    V.card=8 ∧ (restricted V).card=25 := shell_limit s t

end Directions
