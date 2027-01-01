/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreEconomy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! No constant logarithmic price is available in the presence
of one transcendental ratio and an off-line triangle. -/

open Real

theorem escape (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, 1≤log (log k) ∧
      C < log (log k) - log (log (log k)) - 2 - log 4 := by
  filter_upwards [loglog_top.eventually (eventually_ge_atTop 1),
    loglog_top.eventually (eventually_ge_atTop (2*C+12))] with k hk ht
  have hp : 0<log (log k) := zero_lt_one.trans_le hk
  have hh := log_le_sub_one_of_pos (by positivity : 0 < log (log k)/2)
  rw [log_div hp.ne' (by norm_num)] at hh
  exact ⟨hk,by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]⟩

theorem expensive {T : Finset Point} (ht : Transverse T) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k →
      C*k < (excess A T:ℝ)*(1+log (1+(k:ℝ))) := by
  filter_upwards [escape C,eventually_ge_atTop 2] with k hh hk A ha
  subst k
  have hp : 0<(A.card:ℝ) := by positivity
  have hl := strong_lower ht hk hh.1
  rw [mul_comm C]
  refine (mul_lt_mul_of_pos_left hh.2 hp).trans_le (hl.trans ?_)
  exact mul_le_mul_of_nonneg_left
    ((log_le_log hp (by linarith : (A.card:ℝ)≤1+A.card)).trans (le_add_of_nonneg_left zero_le_one))
    (by positivity)

theorem not_affordable {T : Finset Point} (ht : Transverse T) : ¬Affordable T := by
  rintro ⟨C,_,h⟩
  obtain ⟨k,hh,hk⟩ := ((expensive ht C).and (eventually_ge_atTop 2)).exists
  obtain ⟨A,_,_,ha,hu⟩ := h k hk
  exact (hh A ha).not_ge hu

end Fibres

end ComplexGap

end Directions.Critical
