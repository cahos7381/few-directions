/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreEnds

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! A lower bound on one directional entropy from the overlap
with a set having few exits in this direction. -/

open Real

variable {A B S : Finset ℂ} {H : AddSubgroup ℂ} {x t : ℂ}

theorem portion (ha : S ⊆ A) (u : ℝ) (hu : 0<u) :
    (S.card:ℝ)*(log u+1) - u*(∑ x∈S, 1/size A H x) ≤ entropy A H := by
  calc
    _ = ∑ x∈S, (log u + 1 - u * (1/size A H x)) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sum]
    _ ≤ ∑ x∈S, log (size A H x) := by
      apply sum_le_sum
      intro x hx
      have hp := size_pos H (ha hx)
      have h := log_le_sub_one_of_pos (div_pos hu hp)
      rw [log_div hu.ne' hp.ne'] at h
      rw [←mul_div_assoc,mul_one]
      linarith only [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha fun _ hx _ => log_nonneg (size_one H hx)

theorem lower {k e d : ℝ} (ht : t∈H) (hn : t≠0) (he : 0<e) (hk : e≤k)
    (hl : k-d ≤ ((A∩B).card:ℝ)) (hb : ((ends B t).card:ℝ) ≤ e) :
    k*log (k/e) - d*(log (k/e)+1) ≤ entropy A H := by
  have hp : 0<k := he.trans_le hk
  have h₀ : 0<k/e := div_pos hp he
  have h₁ := log_nonneg ((one_le_div he).mpr hk)
  have hx := (end_count (A:=A) (S:=A∩B) inter_subset_left inter_subset_right ht hn).trans hb
  have hv : (k/e) * (∑ x∈A∩B, 1/size A H x) ≤ k := by
    exact (mul_le_mul_of_nonneg_left hx h₀.le).trans_eq (div_mul_cancel₀ _ he.ne')
  apply le_trans _ (portion (S:=A∩B) inter_subset_left _ h₀)
  nlinarith only [hv,mul_le_mul_of_nonneg_right hl (by linarith : 0≤log (k/e)+1)]

end Fibres

end ComplexGap

end Directions.Critical
