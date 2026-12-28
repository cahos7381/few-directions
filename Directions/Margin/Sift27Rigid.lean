module

public import Directions.Margin.Sift27Profile

/-!
# The zero quadratic profile forces the same homothety at all common endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}

theorem det_shift (x y z : ℂ) : det (x-y) z = det x z - det y z := by
  simp only [det,sub_re,sub_im]; ring

theorem det_both (x y z : ℂ) : det (x+y) z = det x z + det y z := by
  simp only [det,add_re,add_im]; ring

theorem coefficient_scale {B C V W : ℂ} (hd : det B C ≠ 0)
    (h : ∀ x, det x C * det (x-B) V - det x B * det (x-C) W = 0) :
    ∃ k : ℝ, V = k • B ∧ W = k • C := by
  have hb : B ≠ 0 := by rintro rfl; simp [det] at hd
  have hc : C ≠ 0 := by rintro rfl; simp [det] at hd
  have hv : det V B = 0 := by
    have ht := h (B+B)
    rw [add_sub_cancel_left,det_both,det_both B B B,det_vanish] at ht
    have hh : det B C * det B V = 0 := by linarith
    rw [det_reverse,(mul_eq_zero.mp hh).resolve_left hd,neg_zero]
  have hw : det W C = 0 := by
    have ht := h (C+C)
    rw [add_sub_cancel_left,det_both,det_both C C B,det_vanish,det_reverse C B] at ht
    have hh : det B C * det C W = 0 := by linarith
    rw [det_reverse,(mul_eq_zero.mp hh).resolve_left hd,neg_zero]
  obtain ⟨k,hk⟩ := collinear_factor hv hb
  obtain ⟨l,hl⟩ := collinear_factor hw hc
  have hf := h (B+C)
  rw [add_sub_cancel_left,add_sub_cancel_right,hk,hl,det_right,det_right,det_both,det_both,
    det_vanish B,det_vanish C,det_reverse C B] at hf
  have hh : (l-k) * (det B C)^2 = 0 := by linarith
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 hd))
  exact ⟨k,hk,he ▸ hl⟩

theorem profile_scale (hd : turn a b c ≠ 0) (hp : ∀ y, profile a b c u v w y = 0) :
    ∃ k : ℝ, v-u = k • (b-a) ∧ w-u = k • (c-a) := by
  refine coefficient_scale hd ?_
  intro x
  have h := hp (x+a)
  rw [profile,add_sub_cancel_right,show x+a-b=x-(b-a) by ring,
    show x+a-c=x-(c-a) by ring] at h
  rw [show v-u=-(u-v) by ring,show w-u=-(u-w) by ring,
    show ∀ p q, det p (-q) = -det p q from fun p q => by simp [det]; ring,
    show ∀ p q, det p (-q) = -det p q from fun p q => by simp [det]; ring]
  linarith

def move (k : ℝ) (a u y : ℂ) : ℂ := u + k • (y-a)

theorem align_coordinate (ha : Align a u y z) (hb : Align b v y z)
    (he : v-u = k • (b-a)) :
    det (b-a) (z - move k a u y) = 0 := by
  rw [move,← sub_sub,det_diff,align_sub ha hb,det_right]
  rw [show u-v=-(k • (b-a)) by rw [← he]; ring,← neg_smul,det_right]
  rw [det_reverse (y-b) (b-a),show y-b = (y-a)-(b-a) by ring,det_diff,det_vanish]
  ring

theorem common_move (hd : turn a b c ≠ 0) (hv : v-u = k • (b-a)) (hw : w-u = k • (c-a))
    (h₁ : Align a u y z) (h₂ : Align b v y z) (h₃ : Align c w y z) :
    z = move k a u y :=
  sub_eq_zero.mp (zero_by_basis hd (align_coordinate h₁ h₂ hv) (align_coordinate h₁ h₃ hw))

theorem move_sub (k : ℝ) (a u x y : ℂ) :
    move k a u y - move k a u x = k • (y-x) := by
  rw [move,move,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right]

theorem align_move (h : Align x v y (move k a u y)) :
    det (y-x) (move k a u x-v) = 0 := by
  unfold Align at h
  rw [show move k a u y - v = (move k a u x - v) +
    (move k a u y - move k a u x) by ring,move_sub] at h
  rw [det_reverse,det_both,det_left,det_vanish] at h
  rw [det_reverse]
  linarith

end Directions.BandGap.Sift
