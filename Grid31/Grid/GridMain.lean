/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridResult
public import Grid31.Model.ModelEnd
public import Grid31.Pell.PellEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Maximum number of points of the lattice square [0,N]² on a
nonsingular real conic, with the exact equality cases for large N.
The coefficients of the conic are arbitrary real numbers and may vary with N. -/

/-- For every sufficiently large N there is an attainable exact maximum
and every equality case has the specified orientation, dilation and placement. -/
theorem grid_sharp : ∀ᶠ N in atTop, Sharp N :=
  sharp_of_inputs integralModel nonParabolic

/-- The numerical answer in terms of integer operations and the floor square root. -/
theorem grid_maximum : ∀ᶠ N : ℕ in atTop,
    IsGreatest {n : ℕ | ∃ F : Form ℝ, F.disc ≠ 0 ∧ (locus N F).card = n}
      (2*((2*((1+Nat.sqrt (24*N+1))/2)+1)/3)) := by
  filter_upwards [grid_sharp] with N h
  rw [← count_formula]
  refine ⟨h.attained,?_⟩
  rintro n ⟨F,hf,rfl⟩
  exact h.upper F hf

/-- This gives the leading constant with an absolute error at most two. -/
theorem grid_asymptotic : ∀ᶠ N : ℕ in atTop,
    ∃ m : ℕ, IsGreatest {n : ℕ | ∃ F : Form ℝ, F.disc ≠ 0 ∧ (locus N F).card = n} m ∧
      |(m:ℝ) - 4*Real.sqrt 6/3*Real.sqrt N| ≤ 2 := by
  filter_upwards [grid_maximum] with N h
  rw [← count_formula] at h
  exact ⟨_,h,by push_cast;exact count_error N⟩

/-- The classification refers to the whole plane equation up to a nonzero scalar.
The last clause identifies the full lattice trace for every admissible placement. -/
theorem grid_equality : ∀ᶠ N : ℕ in atTop,
    (∀ G : Form ℝ, (G.disc ≠ 0 ∧ (locus N G).card = 2*count N) ↔
      ∃ p : Shape N, p.Matches G) ∧
    (∀ p : Shape N, p.model.disc ≠ 0 ∧ locus N p.model = p.trace ∧
      p.trace.card = 2*count N) := by
  filter_upwards [grid_sharp] with N h
  exact ⟨h.classify,fun p => ⟨p.model_nonsingular,h.exact_trace _ p p.model_matches,p.trace_card⟩⟩

/-- Any maximal subset on the curve is the full parameter set in the classification. -/
theorem grid_full : ∀ᶠ N in atTop, Complete N :=
  complete_of_inputs integralModel nonParabolic

end Directions.Grid
