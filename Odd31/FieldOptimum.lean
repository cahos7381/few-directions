/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FieldProfiles

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace FieldCosts

/-! The exact optimum for a common number field of bounded degree. -/

open Module ShortAsym

/-- Maximum number of sporadic affine classes supported by one real
number field of degree at most d, for d positive. -/
def optimum (d : ℕ) : ℕ :=
  if 24 ≤ d then 117 else if 8 ≤ d then 116 else if 4 ≤ d then 114 else
  if 2 ≤ d then 96 else 75

def winner (d : ℕ) : Profile := ⟨decide (2 ≤ d),decide (4 ≤ d),
  decide (8 ≤ d),decide (24 ≤ d)⟩

theorem optimum_mono : Monotone optimum := by
  intro a b hab
  unfold optimum
  split_ifs <;> omega

theorem winner_score (d : ℕ) : (winner d).score = optimum d := by
  simp only [winner,Profile.score,decide_eq_true_eq,optimum]
  split_ifs <;> omega

theorem winner_degree {d : ℕ} (hd : 0 < d) : (winner d).degree ≤ d := by
  simp only [winner,Profile.degree,expense,decide_eq_true_eq]
  split_ifs <;> omega

theorem Profile.score_bound (p : Profile) : p.score ≤ optimum p.degree := by
  have ht : ∀ a b c d : Bool, (Profile.mk a b c d).score ≤
      optimum (Profile.mk a b c d).degree := by decide +kernel
  cases p
  apply ht

theorem field_bound (K : RealField) [FiniteDimensional ℚ K] :
    (sporadicClasses (HasCoordinates K)).ncard ≤ optimum (finrank ℚ K) := by
  rw [score_eq]
  exact (profile K).score_bound.trans
    (optimum_mono (Nat.le_of_dvd Module.finrank_pos (degree_dvd K)))

/-- Both directions of the degree budget problem. -/
theorem exact_budget {d : ℕ} (hd : 0 < d) :
    IsGreatest {n | ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
       Module.finrank ℚ K ≤ d ∧ (sporadicClasses (HasCoordinates K)).ncard = n}
      (optimum d) := by
  refine ⟨⟨(winner d).field,(winner d).finite,?_,(winner d).count.trans (winner_score d)⟩,?_⟩
  · rw [Profile.field_degree]
    exact winner_degree hd
  rintro _ ⟨K,hf,hk,rfl⟩
  exact (field_bound K).trans (optimum_mono hk)

theorem full_iff (K : RealField) :
    (sporadicClasses (HasCoordinates K)).ncard = 117 ↔ all ≤ K := by
  rw [sporadic_coordinate_count,all_le]
  have h₂ : rad 2 = Real.sqrt 2 := by simp [rad]
  have h₃ : rad 3 = Real.sqrt 3 := by simp [rad]
  have h₅ : rad 5 = Real.sqrt 5 := by simp [rad]
  rw [h₂,h₃,h₅]
  split_ifs <;> simp_all

/-- The smallest common field for every class. -/
theorem full_field :
    finrank ℚ all = 24 ∧
    (sporadicClasses (HasCoordinates all)).ncard = 117 ∧
    ∀ K : RealField, (sporadicClasses (HasCoordinates K)).ncard = 117 →
      all ≤ K ∧ 24 ∣ finrank ℚ K := by
  refine ⟨all_degree,(full_iff _).mpr le_rfl,fun K hk => ?_⟩
  have he := (full_iff K).mp hk
  exact ⟨he,by rw [←all_degree];exact IntermediateField.finrank_dvd_of_le_right he⟩

end FieldCosts

end Directions.Critical
