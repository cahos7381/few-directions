/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCFractions

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Translation of a test function in the unit interval costs only
the number of points lost under translation. -/

theorem removed {A : Finset ℂ} {E : ℕ} {f : ℂ → ℂ} (hf : Near A E f) :
    (A \ A.image f).card ≤ E := by
  have hu := card_sdiff_add_card_inter A (A.image f)
  have hv := card_sdiff_add_card_inter (A.image f) A
  rw [card_image_of_injective _ hf.1,inter_comm] at hv
  have := hf.2
  omega

theorem weighted_shift {A : Finset ℂ} {E : ℕ} {b : ℂ} {g : ℂ → ℝ}
    (hg : ∀ x, 0≤g x) (hl : ∀ x, g x≤1) (hb : Step A E b) :
    (∑ x∈A, g x) ≤ (∑ x∈A, g (x+b)) + E := by
  let T := A.image (· + b)
  have hh : ∑ x∈A \ T, g x ≤ ∑ _x∈A \ T, (1:ℝ) := sum_le_sum fun x _ => hl x
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  have hu : ∑ x∈A \ T, g x ≤ E := hh.trans (Nat.cast_le.mpr (removed hb))
  have hv : ∑ x∈A ∩ T, g x ≤ ∑ x∈T, g x :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => hg x
  unfold T at hv
  rw [sum_image hb.1.injOn] at hv
  rw [←sum_sdiff (show A ∩ T ⊆ A from inter_subset_left),sdiff_inter_self_left,add_comm]
  exact add_le_add hv hu

namespace Frame

open Real

variable {q : ℂ} {n D P e E : ℕ} {A B : Finset ℂ} (F : Frame q n D P B)

theorem fraction_total (hb : B.Nonempty) (hh : Moves A E B) :
    (B.card:ℝ)*(∑ x∈A, F.fraction A x) ≤ (A.card:ℝ)*(D*P) + B.card*E := by
  have hu := sum_le_sum (fun b h => weighted_shift
    (F.fraction_nonneg A) (F.fraction_le hb A) (b:=b) (hh b h))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm (s:=B)] at hu
  have hv := sum_le_sum (s:=A) (fun x _ => F.fraction_sum A x)
  rw [sum_const,nsmul_eq_mul] at hv
  exact hu.trans (add_le_add_left hv _)

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
