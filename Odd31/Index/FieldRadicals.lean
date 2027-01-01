/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FieldCubic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace FieldCosts

/-! Independence of the three quadratic fields in the sporadic list. -/

open IntermediateField Module ShortAsym

variable {K : RealField} {m n : ℕ}

abbrev rad (n : ℕ) := Real.sqrt n

theorem rad_sq (K : RealField) (n : ℕ) : rad n ^ 2 ∈ K := by
  rw [rad,Real.sq_sqrt (Nat.cast_nonneg n)]
  exact K.natCast_mem _

theorem rad_mul (m n : ℕ) : rad m * rad n = rad (m*n) := by
  rw [rad,rad,rad,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m)]

theorem rad_out (hn : ¬IsSquare n) : rad n ∉ (⊥ : RealField) :=
  fun h => (irrational_sqrt_natCast_iff.mpr hn) (mem_bot.mp h)

theorem rad_absent (ha : rad m ∉ K) (hb : rad n ∉ K) (hc : rad (n*m) ∉ K) :
    rad n ∉ step K (rad m) := by
  intro h
  rcases quadratic_split (rad_sq _ _) ha (rad_sq _ _) h with h|h
  · exact hb h
  exact hc (rad_mul n m ▸ h)

def one (a : ℕ) : RealField := step ⊥ (rad a)
def two (a b : ℕ) : RealField := step (one a) (rad b)
def three : RealField := step (two 5 2) (rad 3)
def all : RealField := step three h

theorem one_degree (hn : ¬IsSquare n) : finrank ℚ (one n) = 2 := by
  rw [one,quadratic_step (rad_sq _ _) (rad_out hn),IntermediateField.finrank_bot,one_mul]

theorem two_degree (hm : ¬IsSquare m) (hn : ¬IsSquare n) (hmn : ¬IsSquare (n*m)) :
    finrank ℚ (two m n) = 4 := by
  have he : rad n ∉ one m := rad_absent (rad_out hm) (rad_out hn) (rad_out hmn)
  rw [two,quadratic_step (rad_sq _ _) he,one_degree hm]

theorem three_degree : finrank ℚ three = 8 := by
  have h₅ : rad 5 ∉ (⊥ : RealField) := rad_out (by decide +kernel)
  have h₂ : rad 2 ∉ one 5 := rad_absent h₅ (rad_out (by decide +kernel)) (rad_out (by decide +kernel))
  have h₃ : rad 3 ∉ one 5 := rad_absent h₅ (rad_out (by decide +kernel)) (rad_out (by decide +kernel))
  have h₆ : rad (3*2) ∉ one 5 := rad_absent h₅ (rad_out (by decide +kernel)) (rad_out (by decide +kernel))
  have he : rad 3 ∉ two 5 2 := rad_absent h₂ h₃ h₆
  rw [three,quadratic_step (rad_sq _ _) he,two_degree (by decide +kernel) (by decide +kernel) (by decide +kernel)]

theorem all_degree : finrank ℚ all = 24 := by
  have hn : h ∉ three := fun hmem => by
    have hh := cubic_dvd hmem
    rw [three_degree] at hh
    omega
  rw [all,cubic_step hn,three_degree]

theorem one_le : one n ≤ K ↔ rad n ∈ K := by rw [one,step_le,and_iff_right bot_le]

theorem two_le : two m n ≤ K ↔ rad m ∈ K ∧ rad n ∈ K := by rw [two,step_le,one_le]

theorem three_le : three ≤ K ↔ rad 5 ∈ K ∧ rad 2 ∈ K ∧ rad 3 ∈ K := by
  rw [three,step_le,two_le,and_assoc]

theorem all_le : all ≤ K ↔ rad 5 ∈ K ∧ rad 2 ∈ K ∧ rad 3 ∈ K ∧ h ∈ K := by
  rw [all,step_le,three_le,and_assoc,and_assoc]

theorem one_dvd (hn : ¬IsSquare n) (h : rad n ∈ K) : 2 ∣ finrank ℚ K := by
  rw [←one_degree hn]
  exact finrank_dvd_of_le_right (one_le.mpr h)

theorem two_dvd (hm : ¬IsSquare m) (hn : ¬IsSquare n) (hmn : ¬IsSquare (n*m))
    (hx : rad m ∈ K) (hy : rad n ∈ K) : 4 ∣ finrank ℚ K := by
  rw [←two_degree hm hn hmn]
  exact finrank_dvd_of_le_right (two_le.mpr ⟨hx,hy⟩)

theorem three_dvd (h₅ : rad 5 ∈ K) (h₂ : rad 2 ∈ K) (h₃ : rad 3 ∈ K) :
    8 ∣ finrank ℚ K := by
  rw [←three_degree]
  exact finrank_dvd_of_le_right (three_le.mpr ⟨h₅,h₂,h₃⟩)

theorem all_dvd (h₅ : rad 5 ∈ K) (h₂ : rad 2 ∈ K) (h₃ : rad 3 ∈ K) (hc : h ∈ K) :
    24 ∣ finrank ℚ K := by
  rw [←all_degree]
  exact finrank_dvd_of_le_right (all_le.mpr ⟨h₅,h₂,h₃,hc⟩)

end FieldCosts

end Directions.Critical
