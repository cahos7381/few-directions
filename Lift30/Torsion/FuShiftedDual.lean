/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSecantClasses

/-!
# Polar duality interchanges the shifted sign classes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu

open scoped ComplexConjugate

variable {m : ℕ} {r : ℂ} {σ : ℂ ≃+* ℂ}

namespace Secant

variable (a : Secant m (-1) r)

theorem dual_chord (hr : r ≠ 0) :
    a.x + a.y⁻¹ = r⁻¹*(1+a.x*a.y⁻¹) := by
  have hn := a.second
  field_simp
  linear_combination -a.chord

theorem dual_proper (hr : r ≠ 0) : 1+a.x*a.y⁻¹ ≠ 0 := by
  intro hh
  apply mul_ne_zero hr a.proper
  have ht : a.x + a.y = 0 := by
    linear_combination a.y*hh - a.x*inv_mul_cancel₀ a.second
  exact a.chord.symm.trans ht

def polar (hr : r ≠ 0) : Secant m (-1) r⁻¹ :=
  ⟨a.x,a.y⁻¹,a.left,by rw [inv_pow,a.right];norm_num,
    a.first,inv_ne_zero a.second,a.dual_chord hr,a.dual_proper hr⟩

theorem polar_value (hr : r ≠ 0) :
    (a.polar hr).value = r^2*(1+a.value)-1 := by
  apply mul_left_cancel₀ a.factor_ne
  rw [←a.sum_squares]
  change 2*(a.x*a.y)*cosine (a.x*a.y⁻¹) = _
  unfold cosine
  have := a.first
  have := a.second
  field_simp

theorem polar_value_ne {a b : Secant m (-1) r} (hr : r ≠ 0) (he : a.value ≠ b.value) :
    (a.polar hr).value ≠ (b.polar hr).value := by
  rw [polar_value,polar_value,ne_eq,sub_left_inj,mul_right_inj' (pow_ne_zero 2 hr),
    add_right_inj]
  exact he

theorem polar_same (hr : r ≠ 0) : (a.polar hr).same ↔ ¬ a.same := by
  have hn := pow_ne_zero m a.second
  have hi : (a.y^m)⁻¹ = -a.y^m := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,mul_neg,←sq,a.right_square,neg_neg]
  change a.x^m = (a.y⁻¹)^m ↔ _
  rw [inv_pow,hi]
  constructor
  · intro hh he
    apply hn
    exact neg_eq_self.mp (hh.symm.trans he)
  intro hh
  rw [a.different hh,neg_neg]

end Secant

theorem Secondary.inv {r : ℂ} (hr : r ≠ 0) (hv : Secondary r⁻¹) : Secondary r := by
  obtain ⟨z,hz,h⟩ := hv
  refine ⟨z,hz,?_⟩
  rw [inv_pow] at h
  rcases h with h|h
  · exact Or.inr (by rw [←h,mul_inv_cancel₀ (pow_ne_zero 2 hr)])
  exact Or.inl (by
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hr))
    rw [h,inv_mul_cancel₀ (pow_ne_zero 2 hr)])

namespace Shifted

theorem no_three (hr : r ≠ 0) (ho : r^2 ≠ 1)
    {a b c d u : ℂ} (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c)
    (ha : d*a^2+2*r^2*(r^2-1)*a+u=0) (hb : d*b^2+2*r^2*(r^2-1)*b+u=0)
    (hc : d*c^2+2*r^2*(r^2-1)*c+u=0) : False := by
  have hn := (Grid.quadratic_vanish h₁ h₂ h₃ ha hb hc).2.1
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)) (sub_ne_zero.mpr ho) hn

end Shifted


end Fu

end Directions.BandGap.Lift

