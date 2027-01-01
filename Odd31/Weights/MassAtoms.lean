/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassWords
public import Odd31.Boundary.BoundaryDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! An explicit finite-length anti-concentration bound. -/

open Boundary.Words

theorem largest_atom {q : ℝ} (hi : IsIntegral ℤ q) (hm : 1 < mass q ^ 2) (n : ℕ) (x : ℝ) :
    ((univ.filter fun b : Bits n => wordValue q b = x).card : ℝ)
      ≤ (2:ℝ)^n * rate (mass q ^ 2) ^ n := by
  let s := univ.filter fun b : Bits n => wordValue q b = x
  obtain ⟨V,inst₁,inst₂,D,hD⟩ := algebraic_expansion hi
  obtain ⟨u,hu⟩ := D.preimage n
  by_cases hs : s.Nonempty
  · obtain ⟨b,hb⟩ := hs
    refine le_trans ?_ (D.fibre_bound hm u hu (D.sample u b))
    apply Nat.cast_le.mpr
    refine card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact D.coincidences hi hD u ((mem_filter.mp hc).2.trans (mem_filter.mp hb).2.symm)
  change (s.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  have := rate_pos (mass q ^ 2)
  positivity

theorem value_count {q : ℝ} (hi : IsIntegral ℤ q) (hm : 1 < mass q ^ 2) (n : ℕ) :
    (rate (mass q ^ 2))⁻¹ ^ n ≤ ((words q n).card:ℝ) := by
  let s := univ (α := Bits n)
  have hh : Set.MapsTo (wordValue q) (s : Set (Bits n)) (words q n) := fun b _ => wordValue_mem q b
  have he : (2:ℝ)^n = ∑ x ∈ words q n, ((s.filter fun b => wordValue q b=x).card:ℝ) := by
    rw [← Nat.cast_sum,←card_eq_sum_card_fiberwise hh,card_bits]
    norm_cast
  have hr := rate_pos (mass q ^ 2)
  have hu : (2:ℝ)^n ≤ ((words q n).card:ℝ) * ((2:ℝ)^n * rate (mass q ^ 2) ^ n) := by
    calc
      _ = _ := he
      _ ≤ ∑ _x ∈ words q n, ((2:ℝ)^n * rate (mass q ^ 2) ^ n) :=
        sum_le_sum fun x _ => largest_atom hi hm n x
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  convert hu using 1 <;> ring

end MeasureGrowth

end Directions.Critical
