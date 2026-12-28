module

public import Directions.Conic.SpinHeight

/-!
# The direction coordinate induced by the normalization to a circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

def vec (F : PlaneMap) (a : ℝ) := F.linear (axis a)
def phase (F : PlaneMap) (a : ℝ) := code (vec F a)

theorem vec_ne (F : PlaneMap) (a : ℝ) : vec F a ≠ 0 := by
  exact (map_ne_zero_iff _ F.linear.injective).mpr (axis_ne a)

theorem phase_affine (F : PlaneMap) (hx : x≠y) (he : wrap a=code (x-y)) :
    phase F a = code (F x-F y) := by
  have h := code_affine_iff F (axis_ne a) hx
  rw [affine_sub F (axis a) 0,sub_zero] at h
  exact h.mpr he

theorem injective (F : PlaneMap) : Function.Injective (phase F) := by
  intro a b h
  apply wrap_injective
  change code (axis a)=code (axis b)
  have he := code_affine_iff F (axis_ne a) (axis_ne b)
  rw [affine_sub,affine_sub,sub_zero,sub_zero] at he
  exact he.mp h

theorem vec_det (F : PlaneMap) (a b : ℝ) :
    det (vec F a) (vec F b) = (b-a)*det (F.linear 1) (F.linear Complex.I) := by
  have hh (u : ℝ) : vec F u = F.linear 1 + u • F.linear Complex.I := by
    rw [vec,axis,←Complex.real_smul,map_add,map_smul]
  rw [hh,hh]
  simp only [det,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  ring

theorem increase (F : PlaneMap) (hab : a<b) (hc : c<a ∨ b<c) :
    value (vec F a) (vec F b) (phase F c / phase F a) <
      value (vec F a) (vec F b) (phase F c / phase F b) := by
  have h : det (vec F a) (vec F b) ≠ 0 :=
    fun he => hab.ne (injective F ((code_eq_iff_det (vec_ne F a) (vec_ne F b)).mpr he))
  apply rise h (vec_ne F c)
  rw [vec_det,vec_det]
  rw [vec_det] at h
  have hn := (mul_ne_zero_iff.mp h).2
  rw [mul_mul_mul_comm,←sq]
  apply mul_pos _ (sq_pos_of_ne_zero hn)
  rcases hc with hl|hl
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact mul_pos (by linarith) (by linarith)

end Turn

end Directions
