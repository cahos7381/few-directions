/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotAngle

/-!
# The projective pole associated to a nonzero sum of two cotangents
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

def pole (c : ℝ) : ℂ := 1 + 2*I / c

variable {c : ℝ} {r s : ℚ}

theorem tangent (c : ℝ) : Through (pole c) 1 1 := by
  simp only [Through,pole,map_add,map_one,map_div₀,map_mul,map_ofNat,Complex.conj_I,
    Complex.conj_ofReal]
  ring

theorem nonzero (c : ℝ) : pole c ≠ 0 := by
  intro h
  have ht := tangent c
  norm_num [Through,h] at ht

theorem outside (hc : c≠0) : ‖pole c‖ ≠ 1 := by
  have ht := tangent c
  have he : pole c + conj (pole c) = 1 + 1 := by simpa [Through] using ht
  intro h
  have hm := Complex.mul_conj (pole c)
  rw [Complex.normSq_eq_norm_sq,h] at hm
  norm_num at hm
  have hs : (pole c - 1)^2=0 := by linear_combination pole c*he - hm
  have hn := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  exact hc (by simpa [pole] using hn)

theorem quarter (hc : c≠0)
    (hp : pole c = 1+I ∨ pole c = 1-I) : c=2 ∨ c= -2 := by
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  rcases hp with hp | hp
  · left
    have he : (c:ℂ)=2 := by
      unfold pole at hp
      field_simp at hp
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination -hp
    exact_mod_cast he
  · right
    have he : (c:ℂ)= -2 := by
      unfold pole at hp
      field_simp at hp
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hp
    exact_mod_cast he

theorem linearize (hc : c≠0) (hx : x≠1) (hy : y≠1) :
    Through (pole c) x y ↔ (1-x)⁻¹ + (1-y)⁻¹ = 1 + I/2 * c := by
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hy.symm
  simp only [Through,pole,map_add,map_one,map_div₀,map_mul,map_ofNat,Complex.conj_I,
    Complex.conj_ofReal]
  constructor <;> intro h <;> field_simp at h ⊢
  · linear_combination -I*h + 2*(1-x*y)*Complex.I_sq
  · linear_combination I*h + (1-x)*(1-y)*(c:ℂ)*Complex.I_sq

theorem chord_iff (hc : c≠0) (hr : 0<r) (hr' : r<1) (hs : 0<s) (hs' : s<1) :
    Through (pole c) (point r) (point s) ↔
      Real.cot (pi*r) + Real.cot (pi*s) = c := by
  rw [linearize hc (point_ne_one hr hr') (point_ne_one hs hs'),reciprocal hr hr',
    reciprocal hs hs']
  constructor
  · intro he
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [Complex.ofReal_add]
    linear_combination 2*he
  · intro he
    rw [←he,Complex.ofReal_add]
    ring

end Cotangent
