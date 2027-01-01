/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Punctures.PunctureCensus
public import Odd31.Even.EvenCoordinates
public import Odd31.Order.OrderFields
public import Odd31.FieldOptimum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Punctured

/-! Counting the affine classes of actual deleted configurations over a field. -/

open FieldCosts Arithmetic ShortAsym Module

def score (p : Profile) : ℕ :=
  485 + (if p.two then 89 else 0) + (if p.three then 9 else 0) +
    (if p.five then 103 else 0) + (if p.cubic then 5 else 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem table (p : Profile) :
    weighted counts (OddKey.labels.map p.admits) = score p := by
  have he : ∀ a b c d : Bool, weighted counts
      (OddKey.labels.map (Profile.mk a b c d).admits) =
        score (Profile.mk a b c d) := by decide +kernel
  cases p
  apply he

theorem score_eq (K : RealField) :
    (classes (HasCoordinates K)).ncard = score (profile K) := by
  have he : classes (HasCoordinates K) = puncturedClasses (Over K) :=
    classes_eq fun _ _ ha => ha.coordinates_iff.symm.trans (over_iff_coordinates ha.2.noncol).symm
  rw [he,puncturedClasses_count _ (fun _ F h => h.image F),weighted_eq,
    orbit_counts,field_flags,table]

theorem coordinate_count (K : RealField) :
    (classes (HasCoordinates K)).ncard =
      485 + (if Real.sqrt 2 ∈ K then 89 else 0) + (if Real.sqrt 3 ∈ K then 9 else 0) +
      (if Real.sqrt 5 ∈ K then 103 else 0) + (if h ∈ K then 5 else 0) := by
  rw [score_eq]
  simp [score,profile,rad]

def optimum (d : ℕ) : ℕ :=
  if 24 ≤ d then 691 else if 8 ≤ d then 686 else if 4 ≤ d then 677 else
  if 2 ≤ d then 588 else 485

theorem optimum_mono : Monotone optimum := by
  intro a b hab
  unfold optimum
  split_ifs <;> omega

theorem winner_score (d : ℕ) : score (winner d) = optimum d := by
  simp only [winner,score,decide_eq_true_eq,optimum]
  split_ifs <;> omega

theorem score_bound (p : Profile) : score p ≤ optimum p.degree := by
  have ht : ∀ a b c d : Bool, score (Profile.mk a b c d) ≤
      optimum (Profile.mk a b c d).degree := by decide +kernel
  cases p
  apply ht

theorem field_bound (K : RealField) [FiniteDimensional ℚ K] :
    (classes (HasCoordinates K)).ncard ≤ optimum (finrank ℚ K) := by
  rw [score_eq]
  exact (score_bound _).trans
    (optimum_mono (Nat.le_of_dvd Module.finrank_pos (degree_dvd K)))

theorem exact_budget {d : ℕ} (hd : 0 < d) :
    IsGreatest {n | ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
       Module.finrank ℚ K ≤ d ∧ (classes (HasCoordinates K)).ncard = n}
      (optimum d) := by
  refine ⟨⟨(winner d).field,(winner d).finite,?_,?_⟩,?_⟩
  · rw [Profile.field_degree]
    exact winner_degree hd
  · rw [score_eq,Profile.realized,winner_score]
  rintro _ ⟨K,hf,hk,rfl⟩
  exact (field_bound K).trans (optimum_mono hk)

theorem full_iff (K : RealField) :
    (classes (HasCoordinates K)).ncard = 691 ↔ FieldCosts.all ≤ K := by
  rw [score_eq,all_le]
  simp only [score,profile,decide_eq_true_eq]
  split_ifs <;> simp_all

theorem rational_count :
    (classes (HasCoordinates (⊥ : RealField))).ncard = 485 := by
  have hb := field_bound (⊥ : RealField)
  rw [score_eq] at hb ⊢
  have he : finrank ℚ (⊥ : RealField) = 1 := by simp
  rw [he] at hb
  exact le_antisymm hb (by unfold score;omega)

end Punctured

end Directions.Critical
