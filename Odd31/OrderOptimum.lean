/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderFields

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace FieldCosts

/-! Sharp degree thresholds for realizing as many sporadic order types as possible. -/

open Module

def typeOptimum (d : ℕ) : ℕ :=
  if 8 ≤ d then 109 else if 4 ≤ d then 107 else if 2 ≤ d then 92 else 75

def typeWinner (d : ℕ) : Profile :=
  ⟨decide (2 ≤ d),decide (4 ≤ d),decide (8 ≤ d),false⟩

theorem typeOptimum_mono : Monotone typeOptimum := by
  intro a b hab
  unfold typeOptimum
  split_ifs <;> omega

theorem typeWinner_score (d : ℕ) : (typeWinner d).typeScore = typeOptimum d := by
  simp only [typeWinner,Profile.typeScore,Bool.or_eq_true,Bool.false_eq_true,false_or,decide_eq_true_eq,typeOptimum]
  split_ifs <;> omega

theorem typeWinner_degree {d : ℕ} (hd : 0 < d) : (typeWinner d).degree ≤ d := by
  simp [typeWinner,Profile.degree,expense]
  split_ifs <;> omega

theorem Profile.type_bound (p : Profile) : p.typeScore ≤ typeOptimum p.degree := by
  have ht : ∀ a b c d : Bool, (Profile.mk a b c d).typeScore ≤
      typeOptimum (Profile.mk a b c d).degree := by decide +kernel
  cases p
  apply ht

theorem types_bound (K : RealField) [FiniteDimensional ℚ K] :
    (types K).ncard ≤ typeOptimum (finrank ℚ K) := by
  rw [type_score_eq]
  exact (profile K).type_bound.trans
    (typeOptimum_mono (Nat.le_of_dvd Module.finrank_pos (degree_dvd K)))

theorem exact_type_budget {d : ℕ} (hd : 0 < d) :
    IsGreatest {n | ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
       Module.finrank ℚ K ≤ d ∧ (types K).ncard = n} (typeOptimum d) := by
  refine ⟨⟨(typeWinner d).field,(typeWinner d).finite,?_,?_⟩,?_⟩
  · rw [Profile.field_degree]
    exact typeWinner_degree hd
  · rw [type_score_eq,Profile.realized,typeWinner_score]
  rintro _ ⟨K,hf,hk,rfl⟩
  exact (types_bound K).trans (typeOptimum_mono hk)

theorem full_types_iff (K : RealField) :
    (types K).ncard = 109 ↔ three ≤ K := by
  rw [type_score_eq,three_le]
  have ht : ∀ a b c d : Bool, (Profile.mk a b c d).typeScore = 109 ↔ a ∧ b ∧ c := by
    decide +kernel
  simp only [profile,ht,decide_eq_true_eq]

theorem full_type_field :
    finrank ℚ three = 8 ∧ (types three).ncard = 109 ∧
    ∀ K : RealField, (types K).ncard = 109 → three ≤ K ∧ 8 ∣ finrank ℚ K := by
  refine ⟨three_degree,(full_types_iff _).mpr le_rfl,fun K h => ?_⟩
  have he := (full_types_iff K).mp h
  exact ⟨he,by rw [←three_degree];exact IntermediateField.finrank_dvd_of_le_right he⟩

end FieldCosts

end Directions.Critical
