/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedBase
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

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

open scoped IntermediateField.algebraAdjoinAdjoin

private theorem choose_basis (U : Finset ℂ) :
    ∃ Q : Finset ℂ, Q ⊆ U ∧ AlgebraicIndepOn ℚ id (Q:Set ℂ) ∧
      ∀ x ∈ U, IsAlgebraic (IntermediateField.adjoin ℚ (Q:Set ℂ)) x := by
  let F := U.powerset.filter (fun V : Finset ℂ => AlgebraicIndepOn ℚ id (V:Set ℂ))
  have hF : (∅ : Finset ℂ) ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    rw [coe_empty]
    exact algebraicIndependent_empty
  obtain ⟨Q,hQ,hm⟩ := exists_max_image F card ⟨_,hF⟩
  obtain ⟨hu,ha⟩ := mem_filter.mp hQ
  have hv := mem_powerset.mp hu
  refine ⟨Q,hv,ha,?_⟩
  intro x hx
  have h : IsAlgebraic (Algebra.adjoin ℚ (Q:Set ℂ)) x := by
    by_contra! hn
    have h' : x ∉ Q := by
      intro hy
      exact hn (isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hy⟩ :
        Algebra.adjoin ℚ (Q:Set ℂ)))
    have he : AlgebraicIndepOn ℚ id (insert x (Q:Set ℂ)) := by
      refine ha.insert ?_
      rw [Set.image_id]
      exact hn
    have hm' := hm (insert x Q) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,hv⟩), by simpa using he⟩)
    rw [card_insert_of_notMem h'] at hm'
    omega
  exact h.extendScalars (FaithfulSMul.algebraMap_injective _ _)

/-- A finite template contains a transcendence basis of its multipliers. -/
theorem basis (U : Finset ℂ) :
    ∃ d : ℕ, ∃ q : Fin d → ℂ, AlgebraicIndependent ℚ q ∧
      (∀ i, q i ∈ U) ∧
      ∀ x ∈ U, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) x := by
  obtain ⟨Q,hQ,ha,hm⟩ := choose_basis U
  let q : Fin Q.card → ℂ := fun i => (Q.equivFin.symm i).val
  have hr : Set.range q = (Q:Set ℂ) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (Q.equivFin.symm i).property
    intro hx
    exact ⟨Q.equivFin ⟨x,hx⟩, by simp [q]⟩
  refine ⟨Q.card,q,?_,fun i => hQ (Q.equivFin.symm i).property,?_⟩
  · exact AlgebraicIndependent.comp ha Q.equivFin.symm Q.equivFin.symm.injective
  rw [hr]
  exact hm

end Graded

end ComplexGap


end Directions.Critical
