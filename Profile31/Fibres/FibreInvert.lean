/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibrePlane

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! A uniform inverse bound without Lambert W. -/

open Real

theorem inverse {k e c : ℝ} (hk : 1<k) (hL : 1≤log (log k)) (he : 0<e) (hc : 1≤c)
    (h : k * (log (k/(c*e))-1) ≤ e * (1+log k)) :
    k * (log (log k)-log (log (log k))-2-log c) ≤ e * log k := by
  have hp := log_pos hk
  have hn := zero_lt_one.trans hk
  have hl := zero_lt_one.trans_le hL
  have h₀ := zero_lt_one.trans_le hc
  by_cases hx : k * log (log k) ≤ e * log k
  · exact (mul_le_mul_of_nonneg_left (by linarith [log_nonneg hL,log_nonneg hc]) hn.le).trans hx
  have ht : e≤k := by
    apply le_of_mul_le_mul_right _ hp
    exact (le_of_not_ge hx).trans (mul_le_mul_of_nonneg_left
      (by linarith [log_le_sub_one_of_pos hp]) hn.le)
  have hu : log k / log (log k) ≤ k/e := by
    rw [div_le_div_iff₀ hl he,mul_comm (log k)]
    exact le_of_not_ge hx
  have hv := log_le_log (div_pos hp hl) hu
  rw [log_div hp.ne' hl.ne'] at hv
  rw [mul_comm c,div_mul_eq_div_div,log_div (by positivity) h₀.ne'] at h
  linarith only [mul_le_mul_of_nonneg_left hv hn.le,h,ht]

theorem explicit_lower {A : Finset ℂ} {q : ℂ} (ha : 2≤A.card)
    (hl : 1≤log (log A.card)) (hq : 1<‖q‖) (hs : Transcendental ℚ q) :
    (A.card:ℝ)*(log (log A.card)-log (log (log A.card))-2) ≤
      (excess A (triangle q):ℝ)*log A.card := by
  obtain ⟨he,hu⟩ := triangle_lower ha hq hs
  have hk : 1<(A.card:ℝ) := by exact_mod_cast (show 1<A.card by omega)
  simpa using inverse hk hl he (show (1:ℝ)≤1 from le_rfl) (by simpa using hu)

end Fibres

end ComplexGap

end Directions.Critical
