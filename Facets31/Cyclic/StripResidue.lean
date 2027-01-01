/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripInteger
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

namespace Spectrum

/-! Distinct residue classes of exponents remain independent after
adjoining the d-th power of a transcendental element. -/

open IntermediateField Polynomial
variable {d : ℕ} {x y a q : ℂ}

theorem sections (hd : 0<d) (P : Fin d → ℤ[X])
    (h : ∑ i, expand ℤ d (P i) * X^(i:ℕ) = 0) : ∀ i, P i = 0 := by
  intro i
  ext n
  have he := congrArg (fun g : ℤ[X] => g.coeff (d*n+i)) h
  change (∑ j, expand ℤ d (P j) * X^(j:ℕ)).coeff (d*n+i) = (0:ℤ[X]).coeff (d*n+i) at he
  rw [coeff_zero,finsetSum_coeff,sum_eq_single i,coeff_mul_X_pow,coeff_expand_mul' hd] at he
  · exact he
  · intro j _ hj
    rw [coeff_mul_X_pow']
    split
    next hj' =>
      rw [coeff_expand hd,ite_eq_right]
      intro hv
      have hm := (Nat.modEq_iff_dvd' hj').mpr hv
      unfold Nat.ModEq at hm
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt i.isLt] at hm
      exact hj (Fin.ext hm)
    · rfl
  simp

theorem clear (g : Fin d → ℚ⟮q⟯) :
    ∃ a : ℂ, a≠0 ∧ ∃ P : Fin d → ℤ[X], ∀ i, a*(g i:ℂ)=aeval q (P i) := by
  have hh (S : Finset (Fin d)) :
      ∃ a∈Levels.coeff q, a≠0 ∧ ∀ i∈S, a*(g i:ℂ)∈Levels.coeff q := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_mem _,one_ne_zero,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨a,ha,hn,hu⟩ := fraction (g i).property
      obtain ⟨b,hb,hm,hv⟩ := ih
      refine ⟨a*b,mul_mem ha hb,mul_ne_zero hn hm,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [mul_comm a,mul_assoc]
        exact mul_mem hb hu
      rw [mul_assoc]
      exact mul_mem ha (hv _ hj)
  obtain ⟨a,_,ha,hg⟩ := hh univ
  have he (i : Fin d) : ∃ P : ℤ[X], a*(g i:ℂ)=aeval q P := by
    have hi := hg i (mem_univ i)
    rw [Levels.coeff,Algebra.adjoin_singleton_eq_range_aeval] at hi
    exact ⟨_,hi.choose_spec.symm⟩
  exact ⟨a,ha,Classical.skolem.mp he⟩


end Spectrum

end Strip

end Levels

end ComplexGap

end Directions.Critical
