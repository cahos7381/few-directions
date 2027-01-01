/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Finite-word growth at any complex multiplier of infinite order. -/

open MeasureGrowth

def BinaryGrowth : Prop := ∃ a : ℝ, 1<a ∧
  ∀ q : ℂ, q≠0 → (∀ j : ℕ, 0<j → q^j≠1) → ∀ n : ℕ, a^n ≤ ((digits 2 q n).card:ℝ)

theorem largest_atom {q : ℂ} (hi : IsIntegral ℤ q) (hm : 1 < mass q ^ 2) (n : ℕ) (x : ℂ) :
    ((univ.filter fun b : Bits n => value q b = x).card : ℝ)
      ≤ (2:ℝ)^n * rate (mass q ^ 2) ^ n := by
  let s := univ.filter fun b : Bits n => value q b = x
  obtain ⟨V,inst₁,inst₂,D,hD⟩ := transfer hi
  obtain ⟨u,hu⟩ := D.preimage n
  by_cases hs : s.Nonempty
  · obtain ⟨b,hb⟩ := hs
    refine le_trans ?_ (D.fibre_bound hm u hu (D.sample u b))
    apply Nat.cast_le.mpr
    refine card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact preserve D hi hD u ((mem_filter.mp hc).2.trans (mem_filter.mp hb).2.symm)
  change (s.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  have := rate_pos (mass q ^ 2)
  positivity

theorem value_count {q : ℂ} (hi : IsIntegral ℤ q) (hm : 1 < mass q ^ 2) (n : ℕ) :
    (rate (mass q ^ 2))⁻¹ ^ n ≤ ((digits 2 q n).card:ℝ) := by
  let s := univ (α := Bits n)
  have hh : Set.MapsTo (value q) (s : Set (Bits n)) (digits 2 q n) := fun b _ => value_mem q b
  have he : (2:ℝ)^n = ∑ x ∈ digits 2 q n, ((s.filter fun b => value q b=x).card:ℝ) := by
    rw [← Nat.cast_sum,←card_eq_sum_card_fiberwise hh,card_bits]
    norm_cast
  have hr := rate_pos (mass q ^ 2)
  have hu : (2:ℝ)^n ≤ ((digits 2 q n).card:ℝ) * ((2:ℝ)^n * rate (mass q ^ 2) ^ n) := by
    calc
      _ = _ := he
      _ ≤ ∑ _x ∈ digits 2 q n, ((2:ℝ)^n * rate (mass q ^ 2) ^ n) :=
        sum_le_sum fun x _ => largest_atom hi hm n x
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  convert hu using 1 <;> ring

theorem free_words {q : ℂ} (hn : ¬IsIntegral ℤ q) (n : ℕ) :
    2^n ≤ (digits 2 q n).card := by
  have hi : Function.Injective (value q (n:=n)) :=
    fun _ _ h => by_contra fun he => hn (integral_collision he h)
  rw [← card_bits n, ←card_image_of_injective _ hi]
  apply card_le_card
  intro x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  exact value_mem q b

theorem growth_of_bound (h : ∃ b : ℝ, 1<b ∧ ∀ q : ℂ, q≠0 →
    (∀ n : ℕ, 0<n → q^n≠1) → IsIntegral ℤ q → b ≤ mass q) : BinaryGrowth := by
  obtain ⟨b,hb,h⟩ := h
  have h₂ : 1 < b^2 := one_lt_pow₀ hb (by decide)
  have hr : 1 < (rate (b^2))⁻¹ := one_lt_inv₀ (rate_pos _) |>.mpr (rate_lt h₂)
  let a := min 2 (rate (b^2))⁻¹
  have ha : 1<a := lt_min (by norm_num) hr
  have h₀ : 0<a := by linarith
  refine ⟨a,ha,fun q hq hn n => ?_⟩
  by_cases hi : IsIntegral ℤ q
  · have hs := pow_le_pow_left₀ (show 0≤b by linarith) (h q hq hn hi) 2
    refine le_trans ?_ (value_count hi (h₂.trans_le hs) n)
    exact pow_le_pow_left₀ h₀.le ((min_le_right _ _).trans
      (by simpa only [one_div] using one_div_le_one_div_of_le (rate_pos _) (rate_anti hs))) _
  refine (pow_le_pow_left₀ h₀.le (min_le_left _ _) _).trans ?_
  exact_mod_cast free_words hi n

end ComplexGap

end Directions.Critical
