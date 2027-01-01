/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeProfile
public import Facets31.Orders.ExampleIndependent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! At any prescribed finite list of complex multipliers one can
choose real independent vectors over the generated field. -/

variable {d r : ℕ} {q : Fin d → ℂ}

theorem countable_ring (q : Fin d → ℂ) :
    Countable (Algebra.adjoin ℚ (Set.range q)) := by
  have : Countable (MvPolynomial (Set.range q) ℚ) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    exact MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  rw [Algebra.adjoin_eq_range]
  apply Set.Countable.to_subtype
  rw [AlgHom.coe_range]
  exact Set.countable_range _

theorem real_parameter (q : Fin d → ℂ) :
    ∃ t : ℝ, Transcendental (field q) (t:ℂ) := by
  let R := Algebra.adjoin ℚ (Set.range q)
  have : Countable R := countable_ring q
  have : Countable (Polynomial R) := Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hc := Set.countable_iUnion (fun p : Polynomial R => (p.rootSet_finite ℂ).countable)
  have ht := hc.preimage Complex.ofReal_injective
  by_contra! h
  apply Set.not_countable_univ (α:=ℝ)
  refine ht.mono (fun x _ => ?_)
  have ha : IsAlgebraic R (x:ℂ) := IntermediateField.isAlgebraic_adjoin_iff.mp (h x)
  obtain ⟨p,hp,he⟩ := ha
  exact Set.mem_iUnion.mpr ⟨p,Polynomial.mem_rootSet.mpr ⟨hp,he⟩⟩

open Polynomial in
theorem powers {t : ℂ} (ht : Transcendental (field q) t) (r : ℕ) :
    LinearIndependent (field q) (fun i : Fin r => t^i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let p := ∑ j, C (a j)*X^j.val
  have he : p=0 := by
    apply transcendental_iff_injective.mp ht
    simp only [p,_root_.map_sum,_root_.map_mul,_root_.map_pow,aeval_C,aeval_X,map_zero]
    simpa only [Algebra.smul_def] using ha
  have hh := congrArg (fun z : Polynomial (field q) => z.coeff i.val) he
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using hh

theorem real_vectors (q : Fin d → ℂ) (r : ℕ) :
    ∃ v : Fin r → ℂ, LinearIndependent (field q) v ∧ ∀ i, (v i).im=0 := by
  obtain ⟨t,ht⟩ := real_parameter q
  exact ⟨_,powers ht r,fun i => by rw [←Complex.ofReal_pow];rfl⟩

end Heights

end Directions.Critical.ComplexGap.Levels.Free
