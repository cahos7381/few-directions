/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalRatTable

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exact interpretation of a homogeneous integer triple. -/

namespace IndexedSpokes

namespace RatWindow

namespace V

variable {a b u v : V} {A B U W : ℂ}

structure At (a : V) (A : ℂ) : Prop where
  nd : (a.d : ℝ) ≠ 0
  real : (a.x : ℝ) = a.d*A.re
  imag : (a.y : ℝ) = a.d*A.im

theorem At.add (ha : a.At A) (hb : b.At B) : (a+b).At (A+B) := by
  change At ⟨_,_,_⟩ _
  constructor
  · simp only [Int.cast_mul]
    exact mul_ne_zero ha.nd hb.nd
  · simp only [Int.cast_mul,Int.cast_add,ha.real,hb.real,Complex.add_re]
    ring
  simp only [Int.cast_mul,Int.cast_add,ha.imag,hb.imag,Complex.add_im]
  ring

theorem At.sub (ha : a.At A) (hb : b.At B) : (a-b).At (A-B) := by
  change At ⟨_,_,_⟩ _
  constructor
  · simp only [Int.cast_mul]
    exact mul_ne_zero ha.nd hb.nd
  · simp only [Int.cast_mul,Int.cast_sub,ha.real,hb.real,Complex.sub_re]
    ring
  simp only [Int.cast_mul,Int.cast_sub,ha.imag,hb.imag,Complex.sub_im]
  ring

theorem At.cross_cast (ha : a.At A) (hb : b.At B) :
    ((a.cross b : ℤ) : ℝ) = a.d*b.d*det A B := by
  simp only [cross,Int.cast_mul,Int.cast_sub,ha.real,hb.real,ha.imag,hb.imag,det]
  ring

theorem At.cross_zero (ha : a.At A) (hb : b.At B) (he : det A B = 0) :
    a.cross b = 0 := by
  have h := ha.cross_cast hb
  rw [he,mul_zero,Int.cast_eq_zero] at h
  exact h

theorem At.above (ha : a.At A) (he : 0 < A.im) : a.above = true := by
  rw [V.above,decide_eq_true_eq,←Int.cast_pos (R:=ℝ),Int.cast_mul,ha.imag]
  rw [mul_right_comm]
  exact mul_pos ((sq (a.d:ℝ)) ▸ sq_pos_of_ne_zero ha.nd) he

theorem At.ordered (ha : a.At A) (hb : b.At B) (he : 0 < det A B) :
    a.ordered b = true := by
  rw [V.ordered,decide_eq_true_eq,←Int.cast_pos (R:=ℝ),Int.cast_mul,Int.cast_mul,ha.cross_cast hb]
  convert mul_pos (sq_pos_of_ne_zero (mul_ne_zero ha.nd hb.nd)) he using 1
  ring

theorem At.inside (ha : a.At A) (hb : b.At B) (he : a.inside b = true) :
    0 < A.im * det A B := by
  rw [V.inside,decide_eq_true_eq,←Int.cast_pos (R:=ℝ),Int.cast_mul,Int.cast_mul,
    ha.cross_cast hb,ha.imag] at he
  apply pos_of_mul_pos_left _ (sq_nonneg ((a.d:ℝ)*b.d))
  linarith only [he]

theorem At.transfer (ha : a.At A) (he : a.matchesAt b = true) : b.At A := by
  simp only [matchesAt,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at he
  obtain ⟨⟨hd,hx⟩,hy⟩ := he
  have hh : (b.d:ℝ) ≠ 0 := by exact_mod_cast hd
  constructor
  · exact hh
  · have h := congrArg (Int.cast (R:=ℝ)) hx
    rw [Int.cast_mul,Int.cast_mul,ha.real] at h
    apply mul_right_cancel₀ ha.nd
    linarith only [h]
  have h := congrArg (Int.cast (R:=ℝ)) hy
  rw [Int.cast_mul,Int.cast_mul,ha.imag] at h
  apply mul_right_cancel₀ ha.nd
  linarith only [h]

theorem At.hit (ha : a.At A) (hb : b.At B) (hu : u.At U) (hw : v.At W)
    (he : det U W ≠ 0) :
    (V.hit a b u v).At ((det (A-B) W / det U W) • U - A) := by
  have h := (ha.sub hb).cross_cast hw
  have h₁ : (a-b).d = a.d*b.d := rfl
  rw [h₁,Int.cast_mul] at h
  have k := hu.cross_cast hw
  simp only [V.hit]
  constructor
  · rw [Int.cast_mul,Int.cast_mul,k]
    exact mul_ne_zero (mul_ne_zero ha.nd hb.nd) (mul_ne_zero (mul_ne_zero hu.nd hw.nd) he)
  · simp only [Int.cast_sub,Int.cast_mul,h,k,ha.real,hu.real,Complex.sub_re,
      Complex.smul_re,smul_eq_mul]
    field_simp
  simp only [Int.cast_sub,Int.cast_mul,h,k,ha.imag,hu.imag,Complex.sub_im,
    Complex.smul_im,smul_eq_mul]
  field_simp

end V

end RatWindow

end IndexedSpokes

end Directions.Critical
