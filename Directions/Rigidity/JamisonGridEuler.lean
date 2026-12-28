module

public import Directions.Rigidity.Trace27GridSlope

/-!
# Finite Euler inequality and its weighted form on arbitrary square grids
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Wolff.Lattice
variable {n : ℕ} {u : Mesh} {D B : ℝ}

theorem jamison_grid_euler (rise : rising n u) (t : ℝ) :
    (east n u t).card + (north n u t).card ≤ (nodes n u t).card + (faces n u t).card :=
  euler rise t

theorem jamison_grid_levels (rise : rising n u)
    (hu : ∀ i j, i ≤ n → j ≤ n → u i j ≤ B) :
    weight n (n+1) (hor u) B + weight (n+1) n (ver u) B ≤
    weight (n+1) (n+1) (level u) B + weight n n (quad u) B :=
  weighted_euler rise hu

theorem jamison_grid_discrete (rise : rising n u) (s : Slope n u D) :
    box n n (drift u) ≤ 40*n*D :=
  grid_bound rise s

end Directions
