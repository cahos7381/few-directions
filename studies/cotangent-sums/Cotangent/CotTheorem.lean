/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotList

/-!
# Exactly four unordered representations of a nonzero sum occur precisely at ±2
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

open Real (pi)
variable {c : ℝ}

theorem solutions_two : solutions 2 = (positive:Set _) := by
  symm
  apply Set.eq_of_subset_of_ncard_le positive_subset _ (finite (by norm_num))
  rw [Set.ncard_coe_finset,card_positive]
  exact (at_most_four (by norm_num : (2:ℝ)≠0)).1

theorem solutions_neg_two : solutions (-2) = (negative:Set _) := by
  symm
  apply Set.eq_of_subset_of_ncard_le negative_subset _ (finite (by norm_num))
  rw [Set.ncard_coe_finset,card_negative]
  exact (at_most_four (by norm_num : (-2:ℝ)≠0)).1

/-- Each pair is listed in nondescending order, including equal angles. -/
theorem four_iff (hc : c≠0) : (solutions c).ncard = 4 ↔ c=2 ∨ c= -2 := by
  constructor
  · exact fun he => (at_most_four hc).2 he.ge
  · rintro (rfl|rfl)
    · rw [solutions_two,Set.ncard_coe_finset,card_positive]
    · rw [solutions_neg_two,Set.ncard_coe_finset,card_negative]

theorem solutions_zero :
    solutions 0 = {q | 0<q.1 ∧ q.1≤q.2 ∧ q.2<1 ∧ q.1+q.2=1} := by
  ext q
  simp only [solutions,Set.mem_ofPred_eq]
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hc => ?_
  have hx : 0 < pi * (q.1:ℝ) :=
    mul_pos Real.pi_pos (by exact_mod_cast ha)
  have hx' : pi * (q.1:ℝ) < pi :=
    mul_lt_of_lt_one_right Real.pi_pos (by exact_mod_cast hb.trans_lt hc)
  have hy : 0 < pi * (q.2:ℝ) :=
    mul_pos Real.pi_pos (by exact_mod_cast ha.trans_le hb)
  have hy' : pi * (q.2:ℝ) < pi :=
    mul_lt_of_lt_one_right Real.pi_pos (by exact_mod_cast hc)
  have hs := (Real.sin_pos_of_pos_of_lt_pi hx hx').ne'
  have ht := (Real.sin_pos_of_pos_of_lt_pi hy hy').ne'
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin]
  have hsin := Real.sin_eq_zero_iff_of_lt_of_lt
    (show -pi < pi-(pi*(q.1:ℝ)+pi*(q.2:ℝ)) by linarith)
    (by linarith)
  rw [Real.sin_pi_sub,Real.sin_add] at hsin
  constructor
  · intro he
    field_simp at he
    have h := hsin.mp (by linear_combination he)
    have ha' : (q.1:ℝ)+(q.2:ℝ)=1 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linear_combination -h
    exact_mod_cast ha'
  · intro he
    have ha' : (q.1:ℝ)+(q.2:ℝ)=1 := by exact_mod_cast he
    have h := hsin.mpr (by linear_combination -pi*ha')
    field_simp
    linear_combination h

theorem infinite_zero : (solutions 0).Infinite := by
  let f (n : ℕ) : ℚ := 1/(n+2:ℚ)
  let g (n : ℕ) := (f n, 1-f n)
  have hi : Function.Injective g := by
    intro i j h
    have he : f i = f j := congrArg Prod.fst h
    simpa [f,one_div] using he
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hi)
  rw [solutions_zero]
  rintro _ ⟨n,rfl⟩
  have hp : 0<f n := by unfold f;positivity
  have hl : f n≤1/2 := one_div_le_one_div_of_le (by norm_num) (by simp)
  exact ⟨hp,show f n≤1-f n by linarith,sub_lt_self _ hp,add_sub_cancel _ _⟩

theorem finite_iff : (solutions c).Finite ↔ c≠0 := by
  refine ⟨fun hf h => ?_,finite⟩
  rw [h] at hf
  exact hf.not_infinite infinite_zero

theorem classification (hc : c≠0) :
    (solutions c).Finite ∧ (solutions c).ncard ≤ 4 ∧
    ((solutions c).ncard = 4 ↔ c=2 ∨ c= -2) :=
  ⟨finite hc,(at_most_four hc).1,four_iff hc⟩

end Cotangent
