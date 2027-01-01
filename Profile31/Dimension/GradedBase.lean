/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Graded
open Algebraic
variable {P Q : Finset ℂ} {x y u : ℂ} {a b L : ℕ}

theorem over_field (q : Fin d → ℂ) (hx : x ∈ IntermediateField.adjoin ℚ (Set.range q)) :
    IsAlgebraic (Base q) x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem v hv => exact isAlgebraic_algebraMap (⟨v,Algebra.subset_adjoin hv⟩ : Base q)
  | algebraMap r =>
    have ha := Algebraic.rat_over_int
    have h : IsAlgebraic ℤ ((algebraMap ℚ ℂ) r) :=
      (isAlgebraic_algebraMap r).restrictScalars ℤ
    exact h.extendScalars (FaithfulSMul.algebraMap_injective ℤ (Base q))
  | add _ _ _ _ hx hy => exact hx.add hy
  | inv _ _ hx => exact hx.inv
  | mul _ _ _ _ hx hy => exact hx.mul hy

/-- Algebraicity over the specialized polynomial ring and over its fraction field agree. -/
theorem base_iff (q : Fin d → ℂ) (x : ℂ) :
    IsAlgebraic (Base q) x ↔ IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) x := by
  let K := IntermediateField.adjoin ℚ (Set.range q)
  have hi : Base q ≤ K.toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le (fun _ hv => IntermediateField.subset_adjoin ℚ _ hv)
  let : Algebra (Base q) K := (Subalgebra.inclusion hi).toAlgebra
  have : IsScalarTower (Base q) K ℂ := IsScalarTower.of_algebraMap_eq (by intro; rfl)
  have : Algebra.IsAlgebraic (Base q) K := by
    constructor
    intro a
    apply (isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective K ℂ)).mp
    exact over_field q a.property
  exact ⟨fun h => h.extendScalars (show Function.Injective (algebraMap (Base q) K)
    from Subalgebra.inclusion_injective hi), fun h => h.restrictScalars (Base q)⟩

end Graded

end ComplexGap


end Directions.Critical
