/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCPool

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Average neighbour fractions over all digit translations. -/

namespace Frame

variable {q : ℂ} {n D P : ℕ} {B : Finset ℂ} (F : Frame q n D P B)

theorem pool_mass (A : Finset ℂ) (x : ℂ) :
    ∑ b∈B, volume A F.pulled (x+b) ≤ ((F.pool A x).card:ℝ)*(D*P) := by
  let U := F.pool A x
  let C := fun b => hood A F.pulled (x+b)
  have h (b : ℂ) (hb : b∈B) : U.filter (· ∈ C b) = C b := by
    ext y
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun hy => mem_biUnion.mpr ⟨b,hb,hy⟩
  have hu : (∑ b∈B, (C b).card) ≤ U.card*(D*P) := by
    calc
      _ = ∑ b∈B, (U.filter (· ∈ C b)).card :=
        sum_congr rfl fun b hb => congrArg card (h b hb).symm
      _ = ∑ y∈U, (B.filter fun b => y∈C b).card := by
        simp_rw [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _y∈U, D*P := sum_le_sum fun y _ => F.overlap_bound A x y
      _ = _ := by rw [sum_const,smul_eq_mul]
  unfold volume
  unfold C U at hu
  exact_mod_cast hu

theorem fraction_sum (A : Finset ℂ) (x : ℂ) :
    ∑ b∈B, F.fraction A (x+b) ≤ (D:ℝ)*P := by
  let U := F.pool A x
  by_cases he : U.Nonempty
  · have hp : 0<(U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
    calc
      _ ≤ ∑ b∈B, volume A F.pulled (x+b) / U.card :=
        sum_le_sum fun b hb => div_le_div_of_nonneg_left (vol_nonneg ..) hp
          (Nat.cast_le.mpr (F.pool_bound A x hb))
      _ ≤ _ := by
        rw [←sum_div,div_le_iff₀ hp,mul_comm _ (U.card:ℝ)]
        exact F.pool_mass A x
  have hh (b : ℂ) (hb : b∈B) : hood A F.pulled (x+b) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨y,hy⟩
    exact he ⟨y,mem_biUnion.mpr ⟨b,hb,hy⟩⟩
  rw [sum_eq_zero (fun b hb => show F.fraction A (x+b)=0 from by simp [fraction,volume,hh b hb])]
  positivity

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
