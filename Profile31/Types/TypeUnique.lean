/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Types.TypeCompare

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace GrowthTypes

/-! Uniqueness of the exponent and of the logarithmic factor. -/

open Real
variable {d k n : ℕ} {q : Fin d → ℂ} {u : ℂ} {T : Finset Point} {p z : Point}

variable {r s : ℕ} {b t : Bool}

theorem Law.order (hr : Law T r b) (hs : Law T s t) : r≤s := by
  by_contra! h
  obtain ⟨D,hD,hc⟩ := compare hr hs
  obtain ⟨k,hk,hu⟩ := ((eventually_ge_atTop 2).and (scale_small r D hD t)).exists
  have hw := one_W k
  have ht := zero_lt_one.trans_le hw
  have hb : 1≤factor b k ^s := one_le_pow₀ (one_factor b k)
  have hm := mul_lt_mul_of_pos_right hu (show 0<W k^s by positivity)
  apply (hc k hk).not_gt
  apply hm.trans_le
  rw [←pow_succ']
  exact (pow_le_pow_right₀ hw h).trans (le_mul_of_one_le_left (by positivity) hb)

theorem Law.exclusive (hr : Law T r true) (hs : Law T r false) : False := by
  obtain ⟨D,_,hc⟩ := compare hr hs
  obtain ⟨k,hk,hl⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_log_atTop.comp large_W).eventually (eventually_gt_atTop D))).exists
  have hw := zero_lt_one.trans_le (one_W k)
  have hh := hc k hk
  rw [show factor false k=1 by rfl,one_pow,mul_one] at hh
  have hu : D<factor true k := by
    change D < log (W k) at hl
    exact hl.trans_le (le_add_of_nonneg_left zero_le_one)
  have hv := pow_le_pow_right₀ (one_factor true k) hr.positive
  rw [pow_one] at hv
  exact hh.not_gt (mul_lt_mul_of_pos_right (hu.trans_le hv) (by positivity))

theorem Law.unique (hr : Law T r b) (hs : Law T s t) : r=s ∧ b=t := by
  have he := Nat.le_antisymm (hr.order hs) (hs.order hr)
  subst s
  refine ⟨rfl,?_⟩
  cases b <;> cases t
  · rfl
  · exact (hs.exclusive hr).elim
  · exact (hr.exclusive hs).elim
  · rfl

end GrowthTypes

end ComplexGap

end Directions.Critical
