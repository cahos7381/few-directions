/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferPowerCode

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Dominance of one term without a fixed choice of the largest exponent. -/

namespace ComplexGap

namespace Transfer

open MvPolynomial

variable {d m n : ℕ} {q : Fin d → ℂ} {b : ℂ}

variable {ι : Type*} {E : Finset ι} {g : ι → ℂ}

theorem separated_sum (hb : 1<‖b‖) (he : E.Nonempty) {u : ι → ℕ}
    (hu : Set.InjOn u ↑E) (hg : ∀ i∈E,∑ j∈E,‖g j‖<‖b‖^n*‖g i‖) :
    ∑ i∈E,g i*b^(n*u i) ≠ 0 := by
  obtain ⟨i,hi,hm⟩ := E.exists_max_image u he
  let t := fun j => g j*b^(n*u j)
  have hx : 0<‖b‖ := zero_lt_one.trans hb
  have ht : ‖b‖^n*‖∑ j∈E.erase i,t j‖ ≤ (∑ j∈E,‖g j‖)*‖b‖^(n*u i) := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hx.le n)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (f:=fun j => ‖g j‖) (erase_subset i E)
        (fun _ _ _ => norm_nonneg _)) (pow_nonneg hx.le _))
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hs := lt_of_le_of_ne (hm j hj) (fun h => hne (hu hj hi h))
    have hh : n+n*u j≤n*u i := by
      rw [add_comm,←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hs
    rw [show t j=g j*b^(n*u j) from rfl,norm_mul,norm_pow,mul_left_comm,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hh) (norm_nonneg _)
  intro hz
  have hzero : t i + ∑ j∈E.erase i,t j=0 := (add_sum_erase E t hi).trans hz
  rw [←add_eq_zero_iff_neg_eq.mp hzero,norm_neg,show t i=g i*b^(n*u i) from rfl,norm_mul,
    norm_pow,←mul_assoc] at ht
  exact (mul_lt_mul_of_pos_right (hg i hi) (pow_pos hx _)).not_ge ht

theorem eventually_separated (hb : 1<‖b‖) (he : E.Nonempty) (hg : ∀ i∈E,g i≠0)
    {u : ℕ → ι → ℕ} (hu : ∀ᶠ n in atTop,Set.InjOn (u n) ↑E) :
    ∀ᶠ n in atTop,∑ i∈E,g i*b^(n*u n i) ≠ 0 := by
  have ht : ∀ᶠ n : ℕ in atTop,∀ i∈E,∑ j∈E,‖g j‖<‖b‖^n*‖g i‖ := by
    apply (eventually_all_finset E).mpr
    intro i hi
    have hp := (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const
      (norm_pos_iff.mpr (hg i hi))
    exact hp.eventually (eventually_gt_atTop _)
  filter_upwards [hu,ht] with n hn h
  exact separated_sum hb he hn h

end Transfer

end ComplexGap

end Directions.Critical
