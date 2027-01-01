/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Fixed.CGInactiveGeom

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! No logarithmic inequality holds for a fixed inactive template. -/

namespace ComplexGap

namespace Inactive

variable {m n k r H e : ℕ} {C : ℝ}

theorem cost_square (hm : 2 ≤ m) (hk : k ≤ (m^2+1)^H) (r : ℕ) :
    cost k r ≤ (2+2*(H:ℝ))*m := by
  have hu : (k:ℝ)/r ≤ k := by
    by_cases hr : r=0
    · simp [hr]
    exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ r))
  have hv : 1+(k:ℝ)/r ≤ 2 * ((m:ℝ)+1)^(2*H) := by
    have h : k ≤ (m+1)^(2*H) := by
      rw [pow_mul]
      exact hk.trans (Nat.pow_le_pow_left (by nlinarith) _)
    have h₁ : (k:ℝ) ≤ ((m:ℝ)+1)^(2*H) := by exact_mod_cast h
    have h₂ : (1:ℝ) ≤ ((m:ℝ)+1)^(2*H) := one_le_pow₀ (by simp)
    linarith
  have hl := Real.log_le_log (by positivity) hv
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  push_cast at hl
  have h₀ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0<(m:ℝ)+1)) (Nat.cast_nonneg (α:=ℝ) H)
  unfold cost
  linarith

theorem small_product (hC : 0<C) (hm : 2 ≤ m)
    (h : C*((H:ℝ)+(r:ℝ)^2)*(2+2*(H:ℝ)) < m)
    (hl : m^2 ≤ k) (hu : k ≤ (m^2+1)^H) (he : m^2*e ≤ (H+r^2)*k) :
    C * e * cost k r < k := by
  have hm' : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hk : (0:ℝ)<k := by exact_mod_cast (show 0<k from lt_of_lt_of_le (by positivity) hl)
  have hv : (m:ℝ)^2*e ≤ ((H:ℝ)+(r:ℝ)^2)*k := by exact_mod_cast he
  apply (mul_lt_mul_iff_left₀ (show (0:ℝ)<(m:ℝ)^2 by positivity)).mp
  calc
    _ ≤ C * e * ((2+2*(H:ℝ))*m) * (m:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_square hm hu r)
        (by positivity)) (by positivity)
    _ = C * (2+2*(H:ℝ)) * m * ((m:ℝ)^2*e) := by ring
    _ ≤ C * (2+2*(H:ℝ)) * m * (((H:ℝ)+(r:ℝ)^2)*k) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = C * ((H:ℝ)+(r:ℝ)^2)*(2+2*(H:ℝ)) * ((m:ℝ)*k) := by ring
    _ < (m:ℝ) * ((m:ℝ)*k) := mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by ring

end Inactive

theorem inactive (T : Finset Point) (he : ∀ z∈T, z.2≠0) (hT : ¬Admissible T)
    (C : ℝ) (hC : 0<C) (N : ℕ) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ N≤A.card ∧
      C*(excess A T)*cost A.card T.card < (A.card:ℝ) := by
  obtain ⟨H,_,hA⟩ := Inactive.polynomial_examples he hT
  obtain ⟨m,hm⟩ := exists_nat_gt
    (max ((N:ℝ)+2) (C*((H:ℝ)+(T.card:ℝ)^2)*(2+2*(H:ℝ))))
  obtain ⟨hm,h⟩ := max_lt_iff.mp hm
  have h₀ : N+2 < m := by exact_mod_cast hm
  have h₁ := Nat.le_self_pow (by decide : (2:ℕ)≠0) m
  obtain ⟨A,ha,hb,hl,hu,hv⟩ := hA (m^2) (by omega)
  exact ⟨A,ha,hb,by omega,Inactive.small_product hC (by omega) h hl hu hv⟩

end ComplexGap

end Directions.Critical
