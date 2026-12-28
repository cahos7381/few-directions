module

public import Directions.Reduction.VistaDerivative

/-!
# Chordal distance, including the point at infinity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}


def length (x y : ℂ) := Real.sqrt (‖x‖^2+‖y‖^2)

theorem len_sq (x y : ℂ) : length x y ^ 2 = ‖x‖^2+‖y‖^2 :=
  Real.sq_sqrt (by positivity)

theorem len_nn (x y : ℂ) : 0 ≤ length x y := Real.sqrt_nonneg _

theorem len_mul (t x y : ℂ) : length (t*x) (t*y) = ‖t‖ * length x y := by
  apply (pow_left_inj₀ (len_nn ..) (mul_nonneg (norm_nonneg _) (len_nn ..)) (by decide : 2 ≠ 0)).mp
  rw [len_sq,mul_pow,len_sq,norm_mul,norm_mul]
  ring

theorem cauchy (a b c d : ℂ) :
    ‖a‖*‖c‖ + ‖b‖*‖d‖ ≤ length a b * length c d := by
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (len_nn ..) (len_nn ..))).mp
  rw [mul_pow,len_sq,len_sq]
  nlinarith [sq_nonneg (‖a‖*‖d‖-‖b‖*‖c‖)]

theorem len_add (a b c d : ℂ) :
    length (a+c) (b+d) ≤ length a b + length c d := by
  apply (sq_le_sq₀ (len_nn ..) (add_nonneg (len_nn ..) (len_nn ..))).mp
  rw [len_sq,add_sq (length a b),len_sq,len_sq]
  have hl := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le a c)
  have hr := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le b d)
  nlinarith [cauchy a b c d]

def height (t : ℂ) := length t 1
def chord (t u : ℂ) := ‖t-u‖ / (height t * height u)

theorem height_pos (t : ℂ) : 0 < height t := by
  unfold height length
  simp only [norm_one]
  positivity

theorem symm (x y : ℂ) : chord x y = chord y x := by
  rw [chord,chord,norm_sub_rev,mul_comm]

theorem triangle (x y z : ℂ) : chord x z ≤ chord x y + chord y z := by
  have h := len_add ((x-y)*z) ((x-y)*1) ((y-z)*x) ((y-z)*1)
  rw [show (x-y)*z+(y-z)*x = (x-z)*y by ring,
      show (x-y)*1+(y-z)*1 = (x-z)*1 by ring,len_mul,len_mul,len_mul] at h
  change ‖x-z‖ * height y ≤ ‖x-y‖ * height z + ‖y-z‖ * height x at h
  have hx := height_pos x
  have hy := height_pos y
  have hz := height_pos z
  unfold chord
  field_simp
  linarith

theorem left_len (x y : ℂ) : ‖x‖ ≤ length x y := by
  apply (sq_le_sq₀ (norm_nonneg _) (len_nn ..)).mp
  rw [len_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem right_len (x y : ℂ) : ‖y‖ ≤ length x y := by
  apply (sq_le_sq₀ (norm_nonneg _) (len_nn ..)).mp
  rw [len_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

def distTo (x : ℂ) : Option ℂ → ℝ
  | none => 1 / height x
  | some y => chord x y

theorem through (x y : ℂ) (w : Option ℂ) :
    chord x y ≤ distTo x w + distTo y w := by
  cases w with
  | some t => rw [distTo,distTo,symm y t];exact triangle x t y
  | none =>
    rw [distTo,distTo,chord]
    have hx := height_pos x
    have hy := height_pos y
    have hx' : ‖x‖ ≤ height x := left_len ..
    have hy' : ‖y‖ ≤ height y := left_len ..
    field_simp
    linarith [norm_sub_le x y]

theorem chord_pos (hxy : x ≠ y) : 0 < chord x y :=
  div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (mul_pos (height_pos _) (height_pos _))

theorem chord_le (x y : ℂ) : chord x y ≤ 1 := by
  apply (div_le_iff₀ (mul_pos (height_pos x) (height_pos y))).mpr
  have h := cauchy x 1 1 y
  rw [norm_one,mul_one,one_mul,show length 1 y=length y 1 by unfold length;rw [add_comm]] at h
  rw [one_mul]
  exact (norm_sub_le _ _).trans h

theorem dist_nonneg (x : ℂ) (w : Option ℂ) : 0 ≤ distTo x w := by
  have ht := height_pos x
  cases w with
  | none => rw [distTo];positivity
  | some y =>
    have hy := height_pos y
    rw [distTo,chord]
    positivity

end Vista

end Directions
