/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridMain
public import Grid31.Oblique.GridObliqueMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Both square-grid extremal problems, including all equality cases. -/

/-- On all sufficiently large lattice squares the unrestricted and mixed-term
maxima, the equality cases and the respective lattice traces are exact. -/
theorem grid_conics : ∀ᶠ N in atTop, Sharp N ∧ Oblique.Sharp N :=
  grid_sharp.and grid_oblique_sharp

/-- Requiring a nonzero mixed coefficient lowers the exact maximum by two. -/
theorem grid_gap : ∀ᶠ N : ℕ in atTop, ∃ m : ℕ,
    IsGreatest {n : ℕ | ∃ F : Form ℝ, F.disc ≠ 0 ∧ (locus N F).card = n} (m+2) ∧
    IsGreatest {n : ℕ | ∃ F : Form ℝ, F.disc ≠ 0 ∧ F.b ≠ 0 ∧ (locus N F).card = n} m := by
  filter_upwards [grid_maximum,grid_oblique_maximum] with N h h'
  rw [← count_formula] at h h'
  have := count_pos N
  refine ⟨_,?_,h'⟩
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*count N)]

end Directions.Grid
