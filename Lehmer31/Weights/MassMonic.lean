/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! A collision forces integrality, since the last nonzero
coefficient in the difference is a unit. -/

open Polynomial

variable {n : ℕ}

theorem coeff_letter (b : Bits n) (i : Fin n) :
    (wordPolynomial b).coeff i.val = if b i then 1 else 0 := by
  rw [wordPolynomial,finsetSum_coeff,sum_eq_single i]
  · cases b i <;> simp [coeff_X_pow]
  · intro j _ h
    have hn : i.val ≠ j.val := fun e => h (Fin.val_injective e.symm)
    cases b j <;> simp [coeff_X_pow,hn]
  · simp

theorem monic_word_difference {b c : Bits n} {i : Fin n} (hb : b i=true) (hc : c i=false)
    (ht : ∀ j, i<j → b j=c j) : (wordPolynomial b - wordPolynomial c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one i.val
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_sub,sub_eq_zero,wordPolynomial,wordPolynomial,finsetSum_coeff,finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : i<j
    · rw [ht j hj]
    have hn : k ≠ j.val := by omega
    cases b j <;> cases c j <;> simp [coeff_X_pow,hn]
  · simp [coeff_letter,hb,hc]

theorem integrality {q : ℝ} {b c : Bits n} (hne : b≠c)
    (h : wordValue q b = wordValue q c) : IsIntegral ℤ q := by
  let s := univ.filter fun i => b i≠c i
  have hn : s.Nonempty := by
    by_contra hh
    apply hne
    funext i
    by_contra h₀
    exact hh ⟨i,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  let i := s.max' hn
  have hn' : b i ≠ c i := (mem_filter.mp (s.max'_mem hn)).2
  have ht (j : Fin n) (hj : i<j) : b j=c j := by
    by_contra hh
    exact (not_lt_of_ge (s.le_max' j (mem_filter.mpr ⟨mem_univ _,hh⟩))) hj
  cases hb : b i with
  | true =>
    have hc : c i=false := by cases he : c i <;> simp_all only [ne_eq,not_true_eq_false]
    exact ⟨_,monic_word_difference hb hc ht,by rw [← aeval_def,_root_.map_sub,aeval_value,aeval_value,h,sub_self]⟩
  | false =>
    have hc : c i=true := by cases he : c i <;> simp_all only [ne_eq,not_true_eq_false]
    exact ⟨_,monic_word_difference hc hb (fun j hj => (ht j hj).symm),
      by rw [← aeval_def,_root_.map_sub,aeval_value,aeval_value,h,sub_self]⟩

end MeasureGrowth

end Directions.Critical
