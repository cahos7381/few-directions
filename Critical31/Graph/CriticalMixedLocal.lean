/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedInput
public import Critical31.Rational.CriticalRatApply

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Localized tests for a missing direction of a mixed window. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

theorem local_right (hk : 0 < det x y)
    (hl : 0 < z.im * det x z) (hu : 0 < z.im * det z y)
    (hx : 0 ≤ det u x) (hy : 0 < det u y) : 0 < z.im * det u z := by
  have he := congrArg (det u) (decompose x y z hk.ne')
  rw [det_add_right,det_smul_right,det_smul_right] at he
  rw [he,mul_add,←mul_assoc,←mul_assoc,←mul_div_assoc,←mul_div_assoc]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (div_pos hu hk).le hx) (mul_pos (div_pos hl hk) hy)

theorem local_left (hk : 0 < det x y)
    (hl : 0 < z.im * det x z) (hu : 0 < z.im * det z y)
    (hx : 0 < det x u) (hy : 0 ≤ det y u) : 0 < z.im * det z u := by
  have he := congrArg (fun v => det v u) (decompose x y z hk.ne')
  rw [det_add_left,det_smul_left,det_smul_left] at he
  rw [he,mul_add,←mul_assoc,←mul_assoc,←mul_div_assoc,←mul_div_assoc]
  exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hu hk) hx) (mul_nonneg (div_pos hl hk).le hy)

variable (H : MixedFacts m w full)
include H

theorem order_le (hi : i ≤ j) (hj : j < m.length)
    (ha : a < n m i) (hb : b < n m j) : 0 ≤ det (w i a) (w j b) := by
  rcases hi.eq_or_lt with rfl|h
  · rw [H.along _ _ _ hj ha hb]
  exact (H.order _ _ _ _ h hj ha hb).le

theorem local_label (h : MixedHit m w i j b z) (hj : j < m.length)
    (hk : k+1 < m.length) (hl : 0 < z.im * det (w k 0) z)
    (hu : 0 < z.im * det z (w (k+1) 0)) :
    ∃ c d, c < n m k ∧ d < n m (k+1) ∧ det z (w k c+w (k+1) d) = 0 := by
  have hk' := H.pos k (by omega)
  have hk'' := H.pos _ hk
  have hp := H.order k 0 (k+1) 0 (by omega) hk hk' hk''
  have h₁ (t a : ℕ) (ht : t ≤ k) (ha : a < n m t) : z.im * det z (w t a) < 0 := by
    have hh := local_right hp hl hu (order_le H ht (by omega) ha hk')
      (H.order _ _ _ _ (by omega) hk ha hk'')
    rw [det_swap z (w t a),mul_neg] at hh
    exact neg_pos.mp hh
  have h₂ (t a : ℕ) (ht : k < t) (ht' : t < m.length) (ha : a < n m t) :
      0 < z.im * det z (w t a) :=
    local_left hp hl hu (H.order _ _ _ _ ht ht' hk' ha) (order_le H (by omega) ht' hk'' ha)
  obtain ⟨t,_,ht,⟨_,he⟩|⟨c,d,hc,hd,_,he⟩⟩ := h
  · rcases le_or_gt t k with htk|htk
    · have hh := h₁ _ _ htk (H.pos _ (by omega))
      rw [he,mul_zero] at hh;exact hh.false.elim
    have hh := h₂ _ _ htk (by omega) (H.pos _ (by omega))
    rw [he,mul_zero] at hh;exact hh.false.elim
  rcases lt_trichotomy t k with htk|rfl|htk
  · have hh := add_neg (h₁ _ _ htk.le hc) (h₁ _ _ (by omega) hd)
    rw [←mul_add,←det_add_right,he,mul_zero] at hh
    exact hh.false.elim
  · exact ⟨c,d,hc,hd,he⟩
  have hh := add_pos (h₂ _ _ htk (by omega) hc) (h₂ _ _ (by omega) (by omega) hd)
  rw [←mul_add,←det_add_right,he,mul_zero] at hh
  exact hh.false.elim

end MixCert

end Directions.Critical
