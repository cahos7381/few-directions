/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.EGEstimate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

open IntermediateField Alphabet

/-- A single finite alphabet realizes the Mahler growth rate at all
lengths. Enlarging the alphabet preserves the lower bound. -/
theorem digits_lower_eventually (q : ℝ) (hi : IsIntegral ℤ q) :
    ∃ H : ℕ, ∀ H'≥H, ∀ n : ℕ, mass q ^ n ≤ ((digits H' q n).card : ℝ) := by
  have hq : IsIntegral ℚ q := hi.tower_top
  let := adjoin.finiteDimensional hq
  let α := AdjoinSimple.gen ℚ q
  let S := univ.filter (fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => 1<‖σ α‖)
  let σ := fun i : Fin S.card => (S.equivFin.symm i).val
  have hs : Function.Injective (step σ α) := by
    intro i j he
    have hh : σ i=σ j := (adjoin.powerBasis hq).algHom_ext
      (by rw [adjoin.powerBasis_gen];exact he)
    exact S.equivFin.symm.injective (Subtype.ext hh)
  have hu (i : Fin S.card) : step σ α i≠0 := by
    have hh := (mem_filter.mp (S.equivFin.symm i).property).2
    exact norm_pos_iff.mp (zero_lt_one.trans hh)
  have hm : mass q = ∏ i, ‖step σ α i‖ := by
    rw [mass_eq hi]
    calc
      _ = ∏ τ∈S, ‖τ α‖ := by
        unfold S
        rw [prod_filter]
        apply prod_congr rfl
        intro τ _
        by_cases hh : 1 < ‖τ α‖
        · exact (max_eq_right hh.le).trans (ite_eq_left hh).symm
        exact (max_eq_left (le_of_not_gt hh)).trans (ite_eq_right hh).symm
      _ = ∏ i, ‖step σ α i‖ := by
        rw [prod_subtype S (p:=fun τ => τ∈S) (fun _ => Iff.rfl)]
        exact Fintype.prod_equiv S.equivFin _ _ (fun i => by simp [Alphabet.step,σ])
  have h := large_digits (algebraMap ℚ⟮q⟯ ℝ) α σ hs hu
  rw [hm]
  rwa [show algebraMap ℚ⟮q⟯ ℝ α=q from AdjoinSimple.algebraMap_gen ..] at h

theorem digits_sandwich (q : ℝ) (hi : IsIntegral ℤ q) :
    ∃ H : ℕ, ∀ H'≥H, ∀ n : ℕ, mass q ^ n ≤ ((digits H' q n).card : ℝ) ∧
      ((digits H' q n).card : ℝ) ≤ 1+((n:ℝ)*H')^((minpoly ℤ q).natDegree) * mass q ^ n := by
  obtain ⟨H,hH⟩ := digits_lower_eventually q hi
  exact ⟨H,fun H' h n => ⟨hH _ h n,digits_bound_all q hi H' n⟩⟩


end MeasureGrowth


end Directions.Critical
