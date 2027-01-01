/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalAsymCore

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Adjacent letters in the asymmetric case. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v T : ℝ}

theorem flat_plus_two (ht : 1 < T)
    (hh : 1*T < (T-1)*(T^2-1) ∧ Five (T-1) 1 (T^2-1) T) : T = 2 := by
  obtain ⟨hl,he⟩ := hh
  rcases he with he|he|he|he|he
  · have hp : T^2-1 < 1 := by linarith
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hp)]
  · rw [he] at hl
    linarith
  · nlinarith
  · linarith
  have hn : T*(T+1) ≠ 0 := (mul_pos (zero_lt_one.trans ht) (by linarith)).ne'
  apply mul_left_cancel₀ hn
  linarith

theorem large_of_flat_minus (ht : 1 < T) (hh : 1*T⁻¹ < (T-1)*(T-T⁻¹)) :
    0 < T^2-T-1 := by
  have hp := zero_lt_one.trans ht
  have h₁ : 1 < (T-1)*(T^2-1) := by
    have hh' := mul_lt_mul_of_pos_left hh hp
    rw [one_mul,mul_inv_cancel₀ hp.ne',mul_left_comm, mul_sub,mul_inv_cancel₀ hp.ne',←sq] at hh'
    exact hh'
  apply pos_of_mul_pos_left _ hp.le
  linarith

theorem minus_minus_impossible (ht : 1 < T) (hg : 0 < T^2-T-1)
    (hh : Five (T^2-1) T (T-T⁻¹) T⁻¹) : False := by
  have hp := zero_lt_one.trans ht
  have hi := inv_pos.mpr hp
  have ht' := inv_lt_one_of_one_lt₀ ht
  have he := mul_inv_cancel₀ hp.ne'
  have hl : 1 < T-T⁻¹ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  have hh' := mul_pos (add_pos hp zero_lt_one) hg
  rcases hh with h|h|h|h|h
  · linarith [congrArg (T * ·) he]
  · linarith
  · linarith
  · linarith
  have hu : 1 < T^2-1 := by linarith
  linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]

namespace Asym

variable (H : Asym C)
include H

theorem flat_plus (h₁ : C.Flat i) (h₂ : C.Plus (i+1)) : C.T = 2 :=
  flat_plus_two H.strict (H.flat_pair h₁ h₂)

theorem minus_flat (h₁ : C.Minus i) (h₂ : C.Flat (i+1)) : C.T = 2 := by
  have hh := H.minus_pair h₁ h₂
  exact flat_plus_two H.strict ⟨by rw [mul_comm,mul_comm (C.T-1)];exact hh.1,hh.2.flip⟩

theorem flat_minus (h₁ : C.Flat i) (h₂ : C.Minus (i+1)) : 0 < C.T^2-C.T-1 :=
  large_of_flat_minus H.strict (H.flat_pair h₁ h₂).1

theorem minus_minus (h₁ : C.Minus i) (h₂ : C.Minus (i+1)) (hg : 0 < C.T^2-C.T-1) : False :=
  minus_minus_impossible H.strict hg (H.minus_pair h₁ h₂).2

theorem plus_plus (h₁ : C.Plus i) (h₂ : C.Plus (i+1)) (hg : 0 < C.T^2-C.T-1) : False :=
  minus_minus_impossible H.strict hg (H.plus_pair h₁ h₂).2.flip

end Asym

end IndexedSpokes

end Directions.Critical
