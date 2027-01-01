/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGSteps
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Cube

/-! The two-part numerical inequality in the edge bound of the cube. -/

open Real

theorem split_smaller {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    a*log a+b*log b+(2*a)*log 2 ≤ (a+b)*log (a+b) := by
  rcases eq_or_lt_of_le ha with rfl|hp
  · simp
  have hq := hp.trans_le hab
  have hu := log_le_log (show 0<2*a by positivity) (show 2*a≤a+b by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hu
  have hv := strictConcaveOn_log_Ioi.concaveOn.2 (show (2:ℝ)∈Set.Ioi 0 by norm_num)
    (show (1:ℝ)∈Set.Ioi 0 by norm_num) (show 0≤a/b by positivity)
    (sub_nonneg.mpr ((div_le_one hq).mpr hab)) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,mul_zero,add_zero,
    show a/b*2+(1-a/b)*1 = (a+b)/b by field_simp;ring,log_div (by positivity) hq.ne'] at hv
  rw [div_mul_eq_mul_div,div_le_iff₀ hq] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hu ha]

theorem split_bound {a b t : ℝ} (ha : 0≤a) (hb : 0≤b) (hu : t≤2*a) (hv : t≤2*b) :
    a*log a+b*log b+t*log 2 ≤ (a+b)*log (a+b) := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  rcases le_total a b with h|h
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right hu hl) _).trans (split_smaller ha h)
  rw [add_comm (a*_),add_comm a b]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hv hl) _).trans (split_smaller hb h)

end Cube

end ComplexGap

end Directions.Critical
