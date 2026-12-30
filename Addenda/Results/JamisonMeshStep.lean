module

public import Addenda.Angles.AngleSievePeriod

/-!
# Subtraction and finite periods for all angle grids
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open AngleGrid AngleRay AngleSieve
variable {ι : Type} [Fintype ι] {a : ι} {f : ι → ℝ} {z : ι → ℤ}

/-- One can subtract a small weak grid from every large strict one. -/
theorem jamison_mesh_subtraction (hz : onGrid a f N z) (hb : ceilingSize (Fintype.card ι)<N) :
    splitAt a f N z (tinyCost (Fintype.card ι)) :=
  subtract hz hb

/-- A two-way recurrence, usable without a choice of numerators. -/
theorem jamison_mesh_recursion (hf : AngleGrid.normalized a f) (hb : ceilingSize (Fintype.card ι)<N) :
    N∈meshes a f ↔ ∃ M K : ℕ,N=M+K ∧ M∈meshes a f ∧
      K∈AngleSieve.boundary a f ∧ K≤tinyCost (Fintype.card ι) := by
  rw [meshes_support hf]
  exact support_iff hb

/-- The gcd up to (n+1) times the vertex bound is the least eventual period. -/
theorem jamison_mesh_frequency (hf : AngleGrid.normalized a f) :
    0<period a f ∧ period a f≤tinyCost (Fintype.card ι) ∧
    (∀ M∈meshes a f,period a f∣M) ∧
    (∀ M≥onset (Fintype.card ι),M∈meshes a f ↔ period a f∣M) ∧
    (∀ h : ℕ,(∃ H : ℕ,∀ M≥H,M∈meshes a f ↔ M+h∈meshes a f) ↔ period a f∣h) := by
  rw [meshes_support hf]
  exact ⟨period_pos _ _,period_le hf,fun _ => period_dvd,fun _ => support_large hf,
    fun _ => period_iff hf⟩

end Directions
