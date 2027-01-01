/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexSolid

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A E : Finset V} {v : Fin d → V}

/-- Equality in the slice estimate requires exact filling of the remaining
boundary and an exact unit increment of the continuous parameter. -/
theorem cap_layer_eq (hd : 0 < d) (hx : 1 ≤ x) (hxy : x ≤ y) (hz : 1 ≤ z)
    (h : rise d (x+1) - rise d x ≤ rise d z - rise d y)
    (he : cap d z ≤ cap d y + rise d x) :
    y = x ∧ z = x+1 := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have hy := rise_le d xp hxy
  have hxz : x + 1 ≤ z := (rise_le_iff hd (by linarith) (by linarith)).mp (by linarith)
  have hdif : 0 < rise d z - rise d y := by
    linarith [rise_lt hd xp (show x < x+1 by linarith)]
  have hyz : y ≤ z := (rise_le_iff hd yp (by linarith)).mp (by linarith)
  have hxy' : y = x := by
    by_contra hne
    have hlt : x < y := lt_of_le_of_ne hxy (Ne.symm hne)
    rcases le_total (y+1) z with hlong | hshort
    · have hc := cap_mono d (by linarith : 1 ≤ y+1) hlong
      rw [cap_next] at hc
      linarith [rise_lt hd xp hlt]
    have hdz : (d:ℝ)*rise d x ≤ x*(rise d z - rise d y) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h xp.le)
      rw [mul_sub, rise_next]
      exact le_of_eq (by ring)
    have hgap : rise d x < (z-y)*rise d y := by
      have hh := rise_short d yp (sub_nonneg.mpr hyz) (by linarith : z-y ≤ 1)
      rw [add_sub_cancel] at hh
      apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ d by positivity)
      rw [← mul_assoc]
      exact lt_of_le_of_lt hdz ((mul_lt_mul_of_pos_right hlt hdif).trans_le hh)
    have hleft := hdz.trans (mul_le_mul_of_nonneg_right (by linarith : x ≤ z-1) hdif.le)
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ (d+1:ℝ) by positivity)
    rw [mul_add, cap_mul, cap_mul] at he'
    linarith only [hgap, hleft, he']
  refine ⟨hxy', le_antisymm (le_of_not_gt fun hlt => ?_) hxz⟩
  rw [hxy', ← cap_next] at he
  exact (cap_lt d (by linarith) hlt).not_ge he

/-- A cover in dimension `d+1` bounds the volume in terms of a positive
boundary parameter, including when the covered set is empty. -/
theorem Covers.cap_bound {w : Fin (d+1) → V} (h : Covers A E w)
    (hw : LinearIndependent ℚ w) (hd : 0 < d) (hz : 1 ≤ z)
    (he : rise d z = (E.card:ℝ)) : (A.card:ℝ) ≤ cap d z := by
  by_cases ha : A.Nonempty
  · obtain ⟨x, hx, hA⟩ := exists_rise (Nat.succ_pos d) (show 1 ≤ (A.card:ℝ) by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ha))
    have hstep := h.binomial (Nat.succ_pos d) hw hx hA.le
    rw [rise_diff, ← he] at hstep
    have hxz := (rise_le_iff hd (by linarith) (by linarith)).mp hstep
    exact le_trans (by rw [cap_succ, hA]) (cap_mono d (by linarith) hxz)
  · rw [not_nonempty_iff_eq_empty.mp ha, card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hz) (rise_pos d (by linarith : 0 < z)).le)
      (by positivity)

/-- The equality step expressed solely in terms of layer volumes. -/
theorem exact_layer (hd : 0 < d) (hx : 1 ≤ x)
    {a b r t : ℕ} (ha : 0 < a) (hat : a ≤ t)
    (hk : rise (d+1) x = (a:ℝ) + r)
    (he : (b:ℝ) + t ≤ rise d (x+1))
    (hl : ∀ u, 1 ≤ u → rise d u = (a:ℝ) → rise d (u+1) - rise d u ≤ (b:ℝ))
    (hr : ∀ y, 1 ≤ y → rise d y = (t:ℝ) → (r:ℝ) ≤ cap d y) :
    rise d x = (a:ℝ) ∧ a = t ∧ rise d (x+1) - rise d x = (b:ℝ) := by
  have ha₁ : 1 ≤ (a:ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  have hat' : (a:ℝ) ≤ t := by exact_mod_cast hat
  obtain ⟨u, hu, hL⟩ := exists_rise hd ha₁
  obtain ⟨y, hy, hT⟩ := exists_rise hd (ha₁.trans hat')
  have huy : u ≤ y := (rise_le_iff hd (by linarith) (by linarith)).mp (by linarith)
  have hb := hl u hu hL
  obtain ⟨rfl, hx'⟩ := cap_layer_eq hd hu huy (show 1 ≤ x+1 by linarith)
    (by linarith) (by rw [cap_succ]; linarith [hr y hy hT])
  have : x = y := by linarith
  subst x
  exact ⟨hL, by exact_mod_cast hL.symm.trans hT, by linarith⟩

end Simplex

end ComplexGap


end Directions.Critical
