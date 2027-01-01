/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.DimWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

/-! Enlarging a finite set by e points changes the sum of log fibre
sizes on the old points by at most e, uniformly in the subgroup. -/

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}

theorem size_mono (h : A⊆B) (H : AddSubgroup ℂ) (x : ℂ) :
    size A H x ≤ size B H x :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

theorem sum_ratio (h : A⊆B) (H : AddSubgroup ℂ) :
    ∑ x∈A, size B H x / size A H x ≤ (B.card:ℝ) := by
  let f := fun x _y : ℂ => if x∈A then 1/size A H x else (0:ℝ)
  calc
    _ = ∑ x∈A, ∑ y∈cell B H x, f x y := by
      refine sum_congr rfl fun x hx => ?_
      simp only [f,hx,ite_true,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
      rfl
    _ = ∑ x∈B, ∑ y∈cell B H x, f x y :=
      sum_subset h fun x _ hx => by simp [f,hx]
    _ = ∑ y∈B, ∑ x∈cell B H y, f x y := transposed B H f
    _ ≤ ∑ _y∈B, (1:ℝ) := by
      refine sum_le_sum fun y _ => ?_
      unfold f
      rw [←sum_filter]
      have hh : (cell B H y).filter (·∈A) = cell A H y := by
        ext z
        simp only [mem_filter,member]
        exact ⟨fun hz => ⟨hz.2,hz.1.2⟩,fun hz => ⟨⟨h hz.1,hz.2⟩,hz.1⟩⟩
      rw [hh]
      exact unit_fibre _ _ _
    _ = _ := by simp

theorem log_gain (h : A⊆B) (H : AddSubgroup ℂ) :
    ∑ x∈A, (log (size B H x) - log (size A H x)) ≤ (B.card:ℝ) - A.card := by
  calc
    _ ≤ ∑ x∈A, (size B H x/size A H x - 1) := by
      refine sum_le_sum fun x hx => ?_
      have ha := size_pos H hx
      have hb := size_pos H (h hx)
      rw [←log_div hb.ne' ha.ne']
      exact log_le_sub_one_of_pos (by positivity)
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact sub_le_sub (sum_ratio h H) le_rfl


end Label

end ComplexGap

end Directions.Critical
