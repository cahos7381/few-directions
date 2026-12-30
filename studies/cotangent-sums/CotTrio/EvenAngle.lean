/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Conjugate

/-!
# The secant obtained by subtracting two mixed sums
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

theorem nontrivial_square (ha : x≠1) (hb : x≠ -1) : x^2≠1 :=
  fun h => (sq_eq_one_iff.mp h).elim ha hb

theorem minus_sq (h : t^2= -1) : (value t)^2= -1 := by
  have ht : 1-t≠0 := by intro e;rw [←sub_eq_zero.mp e] at h;norm_num at h
  rw [value,div_pow,div_eq_iff (pow_ne_zero 2 ht)]
  linear_combination 2*h

theorem twice (hy : y≠1) (hy' : y≠ -1) (h : value y*b= -1) :
    2*value (y^2)=value y-b := by
  have hy0 : value y≠0 := by intro e;rw [e] at h;norm_num at h
  have h₁ := sub_ne_zero.mpr hy.symm
  have h₂ := sub_ne_zero.mpr (nontrivial_square hy hy').symm
  have ht : 2*value (y^2)*value y=(value y)^2+1 := by
    unfold value
    field_simp
    ring
  apply mul_right_cancel₀ hy0
  linear_combination ht+h

theorem line (hx : x≠1) (hy : y≠1) (ht : t≠1)
    (he : value x+value y=2*value t) : (1+t)*(x+y)=2*(1*t+x*y) := by
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hy.symm
  have h₃ := sub_ne_zero.mpr ht.symm
  unfold value at he
  field_simp at he
  linear_combination he/2

theorem pole_mult (hx : x≠1) (hz : z≠1) (ht : (x*z)^2= -1) :
    (value x*value z+1)^2+(value x+value z)^2=0 := by
  have h₁ := sub_ne_zero.mpr hx.symm
  have h₂ := sub_ne_zero.mpr hz.symm
  have h₃ : 1-x*z≠0 := by intro e;rw [←sub_eq_zero.mp e] at ht;norm_num at ht
  have he : value x*value z+1=value (x*z)*(value x+value z) := by
    unfold value
    field_simp
    ring
  rw [he,mul_pow,minus_sq ht]
  ring

theorem quarter_angle (hh : 0<h) (hx : x∈roots h) (hz : z∈roots h) (hy : y∈roots h)
    (hx' : x≠1) (hz' : z≠1) (hy' : y≠1) (ht : y≠ -1) (h₁ : value y*b= -1)
    (h₂ : value x+value y=value z+b) (h₃ : value y≠b)
    (h₄ : value x+value z≠0) (h₅ : value x*value z≠ -1) :
    (value x-value z)^2= -4 ∧ (value x*value z+1)^2+(value x+value z)^2=0 := by
  have h0 := unit_ne (roots_unit hh hz)
  have h0' := unit_ne (roots_unit hh hy)
  let t := (y^2)⁻¹
  have hr : t∈roots h := inv_mem_roots hh (by rw [sq];exact mul_mem_roots hh hy hy)
  have ht' : t≠1 := by rw [show t=(y^2)⁻¹ from rfl,ne_eq,inv_eq_one];exact nontrivial_square hy' ht
  have he : value x+value z⁻¹=2*value t := by
    rw [inverse h0,show t=(y^2)⁻¹ from rfl,inverse (pow_ne_zero 2 h0')]
    linear_combination h₂+twice hy' ht h₁
  have hnt : 1≠ -t := by
    intro e
    have he' : t= -1 := by linear_combination e
    rw [he'] at he
    simp [value] at he
    have hu : value x+value z⁻¹=0 := he
    rw [inverse h0] at hu
    exact h₃ (by linear_combination h₂-hu)
  have hnz : x≠z⁻¹ := fun e => h₄ (by rw [e,inverse h0,neg_add_cancel])
  have hneg : x≠ -z⁻¹ := fun e => h₅ (mult_neg' hx' hz' (by rw [e,neg_mul,inv_mul_cancel₀ h0]))
  have hsec := line hx' (show z⁻¹≠1 by simpa using hz') ht' he
  have hA := orthogonal hh (one_mem_roots hh) hr hx (inv_mem_roots hh hz)
    ht'.symm hnt hnz hneg hsec
  have hB := orthogonal hh hx (inv_mem_roots hh hz) (one_mem_roots hh) hr hnz hneg
    ht'.symm hnt (by rw [mul_comm (x+_),add_comm (x*_),hsec])
  have hA' : t^2= -1 := by linear_combination hA
  have hB' : (x*z)^2= -1 := by
    rw [inv_pow] at hB
    field_simp at hB
    linear_combination hB
  refine ⟨?_,pole_mult hx' hz' hB'⟩
  rw [inverse h0,←sub_eq_add_neg] at he
  rw [he,mul_pow,minus_sq hA']
  norm_num

end EvenStep

end Cotangent
