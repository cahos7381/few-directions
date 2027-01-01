/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGPairs
public import Lehmer31.Dobrowolski.Dobrowolski

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Effective

/-! Turn a quantitative log Mahler bound into an estimate for every finite word length. -/

open Real MeasureGrowth

theorem exp_two : exp 2 ≤ 16 := by
  rw [show (16:ℝ)=2^4 from by norm_num,← le_log_iff_exp_le (by positivity),log_pow]
  push_cast
  linarith [Param.log_two]

theorem damping {x m : ℝ} (hx : 0≤x) (hu : x≤1) (hm : 0<m) (hl : x ≤ log m) :
    x ≤ 3*(1-damp (m^2)) := by
  have h₁ := log_le_sub_one_of_pos (pow_pos hm 2)
  rw [log_pow] at h₁
  push_cast at h₁
  have h₂ : x/2+1 ≤ exp ((m^2-1)/4) :=
    (show x/2+1 ≤ (m^2-1)/4+1 by linarith).trans (add_one_le_exp _)
  have h₃ : damp (m^2) = (exp ((m^2-1)/4))⁻¹ := by rw [damp,neg_div,exp_neg]
  have h₄ : damp (m^2) ≤ 1-x/3 := by
    rw [h₃,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm (1-x/3)]
    calc
      _ ≤ (x/2+1)*(1-x/3) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by linarith)
  linarith

theorem log_rate {x m : ℝ} (hx : 0≤x) (hu : x≤1) (hm : 0<m) (hl : x ≤ log m) :
    x/51 ≤ log (rate (m^2))⁻¹ := by
  have hd := damping hx hu hm hl
  have he : x/51 ≤ 1-rate (m^2) := by
    have hr : 1-rate (m^2) = (1-damp (m^2))/(exp 2+1) := by
      unfold rate
      field_simp
      ring
    rw [hr,le_div_iff₀ (by positivity)]
    nlinarith [exp_two]
  rw [log_inv]
  linarith [log_le_sub_one_of_pos (rate_pos (m^2))]

def ratio (x : ℝ) := (1+log x)/x

theorem ratio_pos {x : ℝ} (hx : 1≤x) : 0<ratio x :=
  div_pos (by linarith [log_nonneg hx]) (by linarith)

theorem ratio_one {x : ℝ} (hx : 1≤x) : ratio x ≤ 1 := by
  have hp := zero_lt_one.trans_le hx
  rw [ratio,div_le_one hp]
  linarith [log_le_sub_one_of_pos hp]

theorem ratio_anti {x y : ℝ} (hx : 1≤x) (hy : x≤y) : ratio y ≤ ratio x := by
  have hp := zero_lt_one.trans_le hx
  have hq := hp.trans_le hy
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at h
  rw [ratio,ratio,div_le_div_iff₀ hq hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (log_nonneg hx)]

end Effective

end ComplexGap

end Directions.Critical
