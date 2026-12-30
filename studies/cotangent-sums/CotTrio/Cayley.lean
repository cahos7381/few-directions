/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.OddCase

/-!
# The centered cotangent coordinate and sign involution
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace EvenStep
variable {a b c d e f A B C T Z : ℂ}

def value (x : ℂ) := (1+x)/(1-x)

theorem plus (hx : x≠1) : value x=2*Witt.axis x-1 := by
  have hn := sub_ne_zero.mpr hx.symm
  unfold value Witt.axis
  field_simp
  ring

theorem inject (hx : x≠1) (hy : y≠1) (h : value x=value y) : x=y := by
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hy.symm
  unfold value at h
  field_simp at h
  linear_combination h/2

theorem inverse (hx : x≠0) : value x⁻¹= -value x := by
  by_cases h : x=1
  · simp [h,value]
  have h₁ := sub_ne_zero.mpr (Ne.symm h)
  have h₂ := sub_ne_zero.mpr h
  unfold value
  rw [show 1+x⁻¹=(x+1)/x by field_simp,show 1-x⁻¹=(x-1)/x by field_simp]
  field_simp
  ring

theorem negative (hx : x≠1) (hy : x≠ -1) : value (-x)*value x=1 := by
  unfold value
  rw [←sub_eq_add_neg,sub_neg_eq_add,mul_comm,div_mul_div_comm]
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ : 1+x≠0 := fun he => hy (by linear_combination he)
  rw [mul_comm (1+x),div_self (mul_ne_zero h₁ h₂)]

theorem antipodal (hx : x≠1) (hy : y≠1) (h : value x*value y=1) : y= -x := by
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hy.symm
  unfold value at h
  field_simp at h
  linear_combination h/2

theorem mult_neg (hx : x≠1) (hy : y≠1) (h : value x*value y= -1) : x*y= -1 := by
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hy.symm
  unfold value at h
  field_simp at h
  linear_combination h/2

theorem mult_neg' (hx : x≠1) (hy : y≠1) (h : x*y= -1) : value x*value y= -1 := by
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hy.symm
  unfold value
  field_simp
  linear_combination 2*h

theorem sign_change (hx : x≠1) (hy : x≠ -1) (hx' : x≠0) :
    value (-x) ≠ value x := by
  have he : -x≠1 := mt neg_eq_iff_eq_neg.mp hy
  exact fun h => hx' (neg_eq_self.mp (inject he hx h))

theorem value_map (σ : ℂ ≃+* ℂ) (x : ℂ) : σ (value x)=value (σ x) := by
  simp [value]

theorem anti (hh : 0<h) (hx : x∈roots h) : conj (value x)= -value x := by
  have ht := roots_unit hh hx
  rw [show conj (value x)=value (conj x) by simp [value],←Complex.inv_eq_conj ht,inverse (unit_ne ht)]

theorem anti_map (σ : ℂ ≃+* ℂ) (hh : 0<h) (hx : x∈roots h) :
    conj (σ (value x))= -σ (value x) := by
  rw [value_map]
  apply anti hh
  rw [mem_roots hh,←map_pow,(mem_roots hh).mp hx,map_one]


end EvenStep

end Cotangent
