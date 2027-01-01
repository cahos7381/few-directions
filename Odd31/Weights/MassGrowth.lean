/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Weights.MassAtoms
public import Lehmer31.Weights.MassMonic
public import Odd31.Boundary.BoundaryDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! Uniform exponential growth from a real Mahler gap. -/

open Boundary.Words

def BinaryGrowth : Prop := ∃ a : ℝ, 1<a ∧
  ∀ q : ℝ, 1<q → ∀ n : ℕ, a^n ≤ ((words q n).card:ℝ)

theorem free_words {q : ℝ} (hn : ¬IsIntegral ℤ q) (n : ℕ) :
    2^n ≤ (words q n).card := by
  have hi : Function.Injective (wordValue q (n:=n)) :=
    fun _ _ h => by_contra fun he => hn (integrality he h)
  rw [← card_bits n, ←card_image_of_injective _ hi]
  apply card_le_card
  intro x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  exact wordValue_mem q b

theorem exponential_of_lehmer (h : RealLehmer) : BinaryGrowth := by
  obtain ⟨b,hb,h⟩ := h
  have h₂ : 1 < b^2 := one_lt_pow₀ hb (by decide)
  have hr : 1 < (rate (b^2))⁻¹ := one_lt_inv₀ (rate_pos _) |>.mpr (rate_lt h₂)
  let a := min 2 (rate (b^2))⁻¹
  have ha : 1<a := lt_min (by norm_num) hr
  have h₀ : 0<a := by linarith
  refine ⟨a,ha,fun q hq n => ?_⟩
  by_cases hi : IsIntegral ℤ q
  · have hs := pow_le_pow_left₀ (show 0≤b by linarith) (h q hq hi) 2
    refine le_trans ?_ (value_count hi (h₂.trans_le hs) n)
    exact pow_le_pow_left₀ h₀.le ((min_le_right _ _).trans
      (by simpa only [one_div] using one_div_le_one_div_of_le (rate_pos _) (rate_anti hs))) _
  refine (pow_le_pow_left₀ h₀.le (min_le_left _ _) _).trans ?_
  exact_mod_cast free_words hi n

end MeasureGrowth

end Directions.Critical
