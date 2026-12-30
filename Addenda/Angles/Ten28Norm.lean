module

public import Addenda.Angles.Ten28Conjugates

/-!
# A telescoping norm obstruction to a nonsquared axis
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


theorem telescope (he : w*a = 4*(σ a)*z) (n : ℕ) :
    orbit σ w n * a = 4^n * (σ^n) a * orbit σ z n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have hg := congrArg (σ^n) he
    rw [map_mul,map_mul,map_mul,map_ofNat,←RingAut.mul_apply,←pow_succ] at hg
    rw [orbit,orbit,prod_range_succ,prod_range_succ,show (4:ℂ)^(n+1)=4^n*4 from pow_succ _ _]
    unfold orbit at ih
    linear_combination (σ^n) w * ih + (4:ℂ)^n * (∏ i ∈ range n, (σ^i) z) * hg

theorem orbit_bound (h : ∀ τ : ℂ ≃+* ℂ, ‖τ w‖ ≤ 2) (n : ℕ)
    (τ : ℂ ≃+* ℂ) : ‖τ (orbit σ w n)‖ ≤ 2^n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit,prod_range_succ,map_mul,norm_mul,pow_succ]
    exact mul_le_mul ih (h (τ*(σ^n))) (norm_nonneg _) (by positivity)

theorem no_defect {n : ℕ} (hn : 0 < n) (ha : a ≠ 0)
    (hf : (σ^n) a = a) (hi : IsIntegral ℤ z) (he : w*a = 4*(σ a)*z)
    (hb : ∀ τ : ℂ ≃+* ℂ, ‖τ w‖ ≤ 2) : w = 0 := by
  have ht : orbit σ w n = 4^n * orbit σ z n := by
    apply mul_right_cancel₀ ha
    rw [telescope he,hf]
    ring
  have hg : orbit σ z n = 0 := by
    apply small (orbit_integral _ hi _)
    intro τ
    have hm := orbit_bound (σ := σ) hb n τ
    rw [ht,map_mul,map_pow,map_ofNat,norm_mul,norm_pow,show ‖(4:ℂ)‖ = 4 by norm_num] at hm
    have hh : (2:ℝ)^n < 4^n := pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 4^n)
    rw [mul_one]
    exact hm.trans_lt hh
  by_contra hw
  exact orbit_ne σ hw n (ht.trans (by rw [hg,mul_zero]))

end Directions.Ten28
