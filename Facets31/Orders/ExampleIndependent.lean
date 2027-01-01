/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Orders.ExampleRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Examples
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

private theorem countable_adjoin (U : Finset ℝ) :
    Countable (Algebra.adjoin ℚ (↑U : Set ℝ)) := by
  have : Countable (MvPolynomial (↑U : Set ℝ) ℚ) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    exact MvPolynomial.cardinalMk_le_max.trans (sup_le
      (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  rw [Algebra.adjoin_eq_range]
  apply Set.Countable.to_subtype
  rw [AlgHom.coe_range]
  exact Set.countable_range _

private theorem positive_outside (U : Finset ℝ) :
    ∃ x : ℝ, 0 < x ∧ Transcendental (Algebra.adjoin ℚ (↑U : Set ℝ)) x := by
  let R := Algebra.adjoin ℚ (↑U : Set ℝ)
  have : Countable R := countable_adjoin U
  have : Countable (Polynomial R) := Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hc := Set.countable_iUnion (fun p : Polynomial R => (p.rootSet_finite ℝ).countable)
  obtain ⟨x,hx⟩ : ∃ x : ℝ, Transcendental R x := by
    by_contra! h
    apply Set.not_countable_univ (α:=ℝ)
    refine hc.mono (fun x _ => ?_)
    obtain ⟨p,hp,he⟩ := h x
    exact Set.mem_iUnion.mpr ⟨p,Polynomial.mem_rootSet.mpr ⟨hp,he⟩⟩
  rcases hx.ne_zero.lt_or_gt with hn | hp
  · refine ⟨-x,neg_pos.mpr hn,fun h => hx ?_⟩
    simpa using h.neg
  exact ⟨x,hp,hx⟩

theorem independent_set (d : ℕ) :
    ∃ U : Finset ℝ, U.card = d ∧ (∀ x ∈ U, 0 < x) ∧ AlgebraicIndepOn ℚ id (U:Set ℝ) := by
  induction d with
  | zero =>
    refine ⟨∅,rfl,by simp,?_⟩
    rw [coe_empty]
    exact algebraicIndependent_empty
  | succ d ih =>
    obtain ⟨U,hU,hp,hi⟩ := ih
    obtain ⟨x,hx,ht⟩ := positive_outside U
    have hn : x ∉ U := fun h => ht (isAlgebraic_algebraMap
      (⟨x,Algebra.subset_adjoin h⟩ : Algebra.adjoin ℚ (↑U : Set ℝ)))
    refine ⟨insert x U,by rw [card_insert_of_notMem hn,hU],?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact hx
      exact hp _ h
    rw [coe_insert]
    apply hi.insert
    rw [Set.image_id]
    exact ht

/-- Positive real multipliers, algebraically independent even after passing to ℂ. -/
theorem independent (d : ℕ) :
    ∃ q : Fin d → ℂ, AlgebraicIndependent ℚ q ∧
      (∀ i, (q i).im = 0) ∧ (∀ i, 0 < (q i).re) := by
  obtain ⟨U,hU,hp,hi⟩ := independent_set d
  let E := (equivFinOfCardEq hU).symm
  let w := fun i => (E i).val
  have h : AlgebraicIndependent ℚ w := AlgebraicIndependent.comp hi E E.injective
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hf : Function.Injective f := Complex.ofReal_injective
  exact ⟨f ∘ w, h.map' hf, fun _ => rfl, fun i => hp _ (E i).property⟩

end Examples

end ComplexGap


end Directions.Critical
