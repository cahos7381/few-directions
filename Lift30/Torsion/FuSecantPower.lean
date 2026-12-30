/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSecants
public import Lift30.Torsion.FuGalois

/-!
# The powered chord equation in terms of the real part of the chord product
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu

open scoped ComplexConjugate

variable {m : ℕ} {e r x : ℂ} {V : Finset ℂ} {σ : ℂ ≃+* ℂ}

def Squaring (m : ℕ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ z ∈ roots (4*m), σ z = z^(m+2)

def CosineAt (m : ℕ) (a : ℂ) : Prop := ∃ z : ℂ, z^m = 1 ∧ a = cosine z

theorem Squaring.double (hσ : Squaring m σ) (hm : 0 < m) (hx : CosineAt m x) :
    σ x = 2*x^2 - 1 := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hr : z ∈ roots (4*m) := by
    rw [mem_roots (by omega),mul_comm,pow_mul,hz,one_pow]
  have hn := unit_ne (roots_unit (by omega) hr)
  have hs : σ z = z^2 := by rw [hσ _ hr,pow_add,hz,one_mul]
  simp only [cosine,map_div₀,map_add,map_inv₀,map_ofNat,hs]
  field_simp
  ring

theorem Normal.square_off (g : Normal m e r V) : r^2 ≠ 1 := by
  intro h
  rcases sq_eq_one_iff.mp h with rfl|rfl <;> exact g.off (by simp)

namespace Secant
variable (a : Secant m e r)

/-- The signs of the two endpoints agree. In the shifted case they are
both i or both −i. -/
def same : Prop := a.x^m = a.y^m

theorem left_square : (a.x^m)^2 = e := by rw [←pow_mul,mul_comm,a.left]

theorem right_square : (a.y^m)^2 = e := by rw [←pow_mul,mul_comm,a.right]

theorem different (h : ¬ a.same) : a.y^m = -a.x^m := by
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (a.right_square.trans a.left_square.symm)).resolve_left
    (fun he => h he.symm)

theorem same_product (hs : a.same) : (a.x*a.y)^m = e := by
  rw [mul_pow,show a.x^m = a.y^m from hs,←sq,a.right_square]

theorem opposite_product (hs : ¬ a.same) : (a.x*a.y)^m = -e := by
  rw [mul_pow,a.different hs,mul_neg,←sq,a.left_square]

theorem powered (hm : 0 < m) (he : e^2 = 1) (hσ : Squaring m σ) :
    σ r * (1 + a.x^m * a.y^m * (a.x*a.y)^2) = a.x^m*a.x^2 + a.y^m*a.y^2 := by
  have hx : a.x ∈ roots (4*m) := by
    rw [mem_roots (by omega),show 4*m=(2*m)*2 by omega,pow_mul,a.left,he]
  have hy : a.y ∈ roots (4*m) := by
    rw [mem_roots (by omega),show 4*m=(2*m)*2 by omega,pow_mul,a.right,he]
  have hv := congrArg σ a.chord.symm
  simp only [map_add,map_mul,map_one,hσ _ hx,hσ _ hy,pow_add] at hv
  linear_combination hv

theorem sum_formula : (a.x+a.y)^2 = 2*(a.x*a.y)*r^2*(1+a.value) := by
  unfold value
  linear_combination (a.x+a.y+r*(1+a.x*a.y))*a.chord - r^2*cosine_mul a.pair_nonzero

theorem sum_squares : a.x^2+a.y^2 = 2*(a.x*a.y)*(r^2*(1+a.value)-1) := by
  linear_combination a.sum_formula

theorem difference_squares :
    (a.x^2-a.y^2)^2 = (2*(a.x*a.y))^2*r^2*(1+a.value)*(r^2*(1+a.value)-2) := by
  have he : (a.x-a.y)^2 = 2*(a.x*a.y)*(r^2*(1+a.value)-2) := by
    linear_combination a.sum_formula
  rw [sq_sub_sq, mul_pow,a.sum_formula,he]
  ring

theorem product_sum : 1+(a.x*a.y)^2 = 2*(a.x*a.y)*a.value := by
  rw [value,cosine_mul a.pair_nonzero,add_comm]

theorem product_diff : (1-(a.x*a.y)^2)^2 = (2*(a.x*a.y))^2*(a.value^2-1) := by
  linear_combination (1+(a.x*a.y)^2+2*(a.x*a.y)*a.value)*a.product_sum

theorem same_powered (hm : 0 < m) (he : e^2 = 1) (hσ : Squaring m σ) (hs : a.same) :
    σ r * (1 + e * (a.x*a.y)^2) = a.x^m*(a.x^2+a.y^2) := by
  have ht := a.powered hm he hσ
  rw [←mul_pow,a.same_product hs,←show a.x^m = a.y^m from hs,←mul_add] at ht
  exact ht

theorem opposite_powered (hm : 0 < m) (he : e^2 = 1) (hσ : Squaring m σ) (hs : ¬ a.same) :
    σ r * (1 - e * (a.x*a.y)^2) = a.x^m*(a.x^2-a.y^2) := by
  have ht := a.powered hm he hσ
  rw [←mul_pow,a.opposite_product hs,a.different hs,neg_mul,neg_mul,←sub_eq_add_neg,
    ←sub_eq_add_neg,←mul_sub] at ht
  exact ht

end Secant


end Fu

end Directions.BandGap.Lift

