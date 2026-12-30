/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotFive

/-!
# Rational angles as labelled points in the torsion subgroup of the circle
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

open Complex (I)
open Real (pi)

def solutions (c : ℝ) : Set (ℚ × ℚ) :=
  {q | 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 < 1 ∧ Real.cot (pi*q.1) + Real.cot (pi*q.2) = c}

def point (r : ℚ) : ℂ := Complex.exp (r * (2 * (pi:ℂ) * I))

variable {r s : ℚ}

theorem point_injective (hr : 0≤r) (hr' : r<1) (hs : 0≤s) (hs' : s<1)
    (he : point r = point s) : r=s := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  rw [← add_mul] at hn
  have hπ : (pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hi := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hn
  have hi' : r = s+n := by exact_mod_cast hi
  have hlo : (-1:ℤ)<n := by exact_mod_cast (show (-1:ℚ)<n by linarith)
  have hup : n<(1:ℤ) := by exact_mod_cast (show (n:ℚ)<1 by linarith)
  rw [show n=0 by omega,Int.cast_zero,add_zero] at hi'
  exact hi'

theorem point_ne_one (hr : 0<r) (hr' : r<1) : point r ≠ 1 := by
  intro h
  exact hr.ne' (point_injective hr.le hr' le_rfl zero_lt_one (by simp [point] at h ⊢;exact h))

theorem point_root (hh : 0<h) (hd : r.den ∣ h) : point r ∈ Cotangent.roots h := by
  have he : point r ^ r.den = 1 := by
    rw [point,←Complex.exp_natCast_mul,← mul_assoc]
    have hden : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    rw [Rat.cast_def,mul_div_cancel₀ _ hden]
    exact Complex.exp_int_mul_two_pi_mul_I _
  obtain ⟨m,hm⟩ := hd
  rw [mem_roots hh,hm,pow_mul,he,one_pow]

theorem reciprocal (hr : 0<r) (hr' : r<1) :
    (1 - point r)⁻¹ = 1/2 + I/2 * (Real.cot (pi*r):ℂ) := by
  let a := pi * (r:ℝ)
  have ha : 0<a := mul_pos Real.pi_pos (by exact_mod_cast hr)
  have ha' : a<pi := mul_lt_of_lt_one_right Real.pi_pos (by exact_mod_cast hr')
  have hs : Complex.sin (a:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_sin]
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
  have he : point r = (Complex.cos (a:ℂ) + Complex.sin a * I)^2 := by
    rw [←Complex.exp_mul_I,pow_two,←Complex.exp_add,point]
    congr 1
    dsimp [a]
    push_cast
    ring
  rw [he,Complex.ofReal_cot,Complex.cot_eq_cos_div_sin]
  change _ = 1/2 + I/2 * (Complex.cos a / Complex.sin a)
  have hi : 1 - (Complex.cos (a:ℂ) + Complex.sin a * I)^2 =
      2 * Complex.sin a * (Complex.sin a - Complex.cos a * I) := by
    linear_combination -Complex.sin_sq_add_cos_sq (a:ℂ) - (Complex.sin (a:ℂ))^2 * Complex.I_sq
  apply inv_eq_of_mul_eq_one_right
  rw [hi]
  field_simp
  linear_combination Complex.sin_sq_add_cos_sq (a:ℂ) - (Complex.cos (a:ℂ))^2 * Complex.I_sq

end Cotangent
