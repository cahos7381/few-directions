module

public import Lift30.Background.Structure.PolarEighth

/-!
# Antipodal vertices on two distinct secants force a right angle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {p x y z v t : ℂ} {h : ℕ}

theorem antipodal_angle (hh : 0 < h) (he : Even h) (hx : x ∈ roots h)
    (hy : y ∈ roots h) (hz : z ∈ roots h) (hp : ‖p‖ ≠ 1)
    (ht : Touch p 1) (hf : Through p x y) (hg : Through p (-x) z)
    (hxy : x ≠ y) (hxz : -x ≠ z) (hn : y ≠ -x) : x^2 = -1 := by
  have hxu := roots_unit hh hx
  have hzu := roots_unit hh hz
  have hz0 := unit_ne hzu
  have hx' : x^2 ≠ 1 := by
    intro e
    rw [←one_pow 2 (M := ℂ),sq_eq_sq_iff_eq_or_eq_neg] at e
    rcases e with e|e
    · subst x
      exact hxy (through_unique hp norm_one ht hf)
    rw [e,neg_neg] at hg hxz
    exact hxz (through_unique hp norm_one ht hg)
  have hv' : (y/z)^2 ≠ 1 := by
    rw [ne_eq,div_pow,div_eq_iff (pow_ne_zero _ hz0),one_mul,sq_eq_sq_iff_eq_or_eq_neg]
    rw [not_or]
    constructor
    · intro e
      rw [e] at hf
      have hm := through_unique hp hzu hf.swap hg.swap
      exact unit_ne hxu (neg_eq_self.mp hm.symm)
    intro e
    rw [e,Through] at hf
    unfold Through at hg
    apply hn
    linear_combination (hg - hf)/2 + e
  have hone : (1 : ℂ) ∈ roots h := (mem_roots hh).mpr (one_pow _)
  have heq := conjugated hh (Nat.coprime_one_left h) hx hy hone hone
    (Moving.neg_root hh he hx) hz hf ht hg
  simp only [pow_one] at heq
  have h₁ : (x^2)^h = 1 := by rw [←pow_mul,mul_comm,pow_mul,(mem_roots hh).mp hx,one_pow]
  have h₂ : (y/z)^h = 1 := by rw [div_pow,(mem_roots hh).mp hy,(mem_roots hh).mp hz,div_one]
  have int (u : ℂ) (hu : u ∈ roots h) := integral_root hh ((mem_roots hh).mp hu)
  have hi : IsIntegral ℤ (x*(1-y)*(1-z)*z⁻¹) :=
    (((int _ hx).mul (isIntegral_one.sub (int _ hy))).mul
      (isIntegral_one.sub (int _ hz))).mul (int _ (inv_mem_roots hh hz))
  have hc : (1-x^2)*(1-y/z) = 2*(x*(1-y)*(1-z)*z⁻¹) := by
    field_simp
    linear_combination chain_formula heq
  have h₃ := fourth_of_integral hh h₁ h₂ hv' hi hc
  by_contra h
  have h₄ : (x^2)^2 ≠ 1 := by
    rw [ne_eq,←one_pow 2 (M := ℂ),sq_eq_sq_iff_eq_or_eq_neg]
    exact not_or.mpr ⟨hx',h⟩
  have h₅ := fourth_of_integral hh h₂ h₁ h₄ hi (by rw [mul_comm];exact hc)
  have fourth {u : ℂ} (hu : u^4 = 1) (hne : u^2 ≠ 1) : u^2 = -1 := by
    rw [show 4=2*2 by decide,pow_mul,←one_pow 2 (M := ℂ),sq_eq_sq_iff_eq_or_eq_neg] at hu
    exact hu.resolve_left hne
  have h₆ : x^4 = -1 := by rw [show 4=2*2 by decide,pow_mul];exact fourth h₃ h₄
  exact no_eighth hh hx hy hz ht hf hg h₆ (fourth h₅ hv') (div_mul_cancel₀ y hz0).symm

theorem chain_product (hh : 0 < h) (he : Even h) (hy : y ∈ roots h) (hz : z ∈ roots h)
    (hf : Through p x y) (hg : Through p (-x) z) (ht : Touch p 1)
    (hx : x^2 = -1) : (y*z)^4 = 1 := by
  have hc : (1-x^2)*(z-y) = 2*x*(1-y)*(1-z) := by
    apply chain_formula
    unfold pencil
    unfold Through at hf hg
    unfold Touch at ht
    linear_combination ((-x)*z-1)*hf + (1-x*y)*hg + (x*y-(-x)*z)*ht
  rw [hx] at hc
  have hs : 1+y*z = (1+x)*y + (1-x)*z := by
    linear_combination x*hc/2 + (1-y)*(1-z)*hx
  have ht' : (1- -(y*z))*(1- -(y*z)) = 2*(x*y^2+2*y*z-x*z^2) := by
    rw [sub_neg_eq_add,hs]
    linear_combination (y-z)^2*hx
  by_cases h : (y*z)^2 = 1
  · rw [show 4=2*2 by decide,pow_mul,h,one_pow]
  have hq := (mem_roots hh).mp (Moving.neg_root hh he (mul_mem_roots hh hy hz))
  have hx' : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hx];exact isIntegral_one.neg)
  have hy' := integral_root hh ((mem_roots hh).mp hy)
  have hz' := integral_root hh ((mem_roots hh).mp hz)
  have hi : IsIntegral ℤ (x*y^2+2*y*z-x*z^2) := by
    rw [two_mul]
    exact ((hx'.mul (hy'.pow 2)).add ((hy'.add hy').mul hz')).sub (hx'.mul (hz'.pow 2))
  have := fourth_of_integral hh hq hq (by rwa [neg_sq]) hi ht'
  rwa [(show Even 4 by decide).neg_pow] at this

end Polar

end Directions
