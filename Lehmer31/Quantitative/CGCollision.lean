/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Quantitative.CGRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Effective

/-! A coincidence at a specified length bounds the algebraic degree. -/

open Real Polynomial MeasureGrowth

variable {q : ℂ} {n : ℕ}

theorem short_degree (b : Bits n) : (wordPolynomial b).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  cases h : b i <;> simp [i.isLt.le]

theorem collision {b c : Bits n} (hne : b≠c) (he : value q b = value q c) :
    IsIntegral ℤ q ∧ (minpoly ℤ q).natDegree ≤ n := by
  have hi := integral_collision hne he
  have hn : wordPolynomial b - wordPolynomial c ≠ 0 := by
    rw [Ne,sub_eq_zero]
    intro hh
    apply hne
    funext i
    have hz := congrArg (fun p : ℤ[X] => p.coeff i.val) hh
    rw [coeff_letter,coeff_letter] at hz
    cases hb : b i <;> cases hc : c i <;> simp_all
  have hd : minpoly ℤ q ∣ wordPolynomial b - wordPolynomial c :=
    minpoly.isIntegrallyClosed_dvd hi (by rw [_root_.map_sub,aeval_complex,aeval_complex,he,sub_self])
  exact ⟨hi,(natDegree_le_of_dvd hd hn).trans
    ((natDegree_sub_le _ _).trans (max_le (short_degree b) (short_degree c)))⟩

theorem relation_or_full (q : ℂ) (n : ℕ) :
    (IsIntegral ℤ q ∧ (minpoly ℤ q).natDegree ≤ n) ∨ 2^n ≤ (digits 2 q n).card := by
  by_cases hi : Function.Injective (value q (n:=n))
  · right
    rw [←card_bits n,←card_image_of_injective _ hi]
    apply card_le_card
    intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact value_mem q b
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨b,c,he,hn⟩ := hi
  exact Or.inl (collision hn he)

end Effective

end ComplexGap

end Directions.Critical
