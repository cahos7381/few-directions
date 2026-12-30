module

public import Lift30.Background.Rigidity.ShellIsotropicClosure

/-!
# All two and four dimensional checkerboard tilings are affine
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

theorem jamison_root_rigidity (hr : r=2 ∨ r=4) :
    Flow.solutions r=affineTilers r := five_models hr

theorem jamison_root_even_count :
    (Flow.solutions 2).ncard=10 ∧ (Flow.solutions 4).ncard=300 := by
  rw [five_models (Or.inl rfl),five_models (Or.inr rfl),
    (affine_count (by decide : 0<2)).2,(affine_count (by decide : 0<4)).2]
  decide

theorem jamison_root_isotropic {D : Set (Space r 5)} (hr : r=2 ∨ r=4)
    (hc : Flow.covers D) {u v} (hu : u∈D) (hv : v∈D) :
    ∑ i, (u i-v i)^2=0 :=
  zero_on_diff hr hc hu hv

end Directions
