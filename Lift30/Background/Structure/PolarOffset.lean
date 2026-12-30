module

public import Lift30.Background.Structure.PolarChain

/-!
# Arithmetic of the displacement along a tangent
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {p x y z s b : ℂ}

def Offset (s : ℂ) : Prop :=
  (∃ u : ℂ, IsIntegral ℤ u ∧ s^2 = 2*u) ∧
  ∃ v : ℂ, IsIntegral ℤ v ∧ 2 = s^2*v

theorem two_int : IsIntegral ℤ (2 : ℂ) := by
  simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 2)

theorem offset_unit (hb : b^2 = -1) (hs : s^2 = -2*(1+b*s)) : Offset s := by
  have h₁ : IsIntegral ℤ b := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hb];exact isIntegral_one.neg)
  have h₂ : IsIntegral ℤ (s+b) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [show (s+b)^2 = -(2+1) by linear_combination hs+hb]
    exact (two_int.add isIntegral_one).neg
  have h₃ : IsIntegral ℤ s := by simpa using h₂.sub h₁
  have hu := (isIntegral_one.add (h₁.mul h₃)).neg
  refine ⟨⟨_,hu,by rw [hs];ring⟩,⟨_,((two_int.add isIntegral_one).sub (h₁.mul h₃)).neg,?_⟩⟩
  linear_combination (1-b*s)*hs + 2*s^2*hb

theorem offset_of_fourth (hb : b^4 = 1) (he : s^2+2*s+2 = b*(s^2-2*s+2))
    (hn : s ≠ 0) : Offset s := by
  rw [show 4=2*2 by decide,pow_mul,←one_pow 2 (M := ℂ),sq_eq_sq_iff_eq_or_eq_neg] at hb
  rcases hb with hb|hb
  · rw [←one_pow 2 (M := ℂ),sq_eq_sq_iff_eq_or_eq_neg] at hb
    rcases hb with rfl|rfl
    · exact (hn (by linear_combination he/4)).elim
    have h₁ : s^2 = -2 := by linear_combination he/2
    exact ⟨⟨_,isIntegral_one.neg,by rw [h₁];ring⟩,⟨_,isIntegral_one.neg,by rw [h₁];ring⟩⟩
  apply offset_unit hb
  apply mul_left_cancel₀ (show 1-b ≠ 0 by
    intro h;rw [←sub_eq_zero.mp h] at hb;norm_num at hb)
  linear_combination he - 2*s*hb

theorem offset (hf : Through p x y) (hg : Through p (-x) z) (ht : Touch p 1)
    (hx : x^2 = -1) (hb : (y*z)^4 = 1) (hp : ‖p‖ ≠ 1) : Offset (p-1) := by
  have hr : (p-x)*(p+x) = y*z*((1-x*conj p)*(1+x*conj p)) := by
    unfold Through at hf hg
    linear_combination (p+x)*hf + y*(1-x*conj p)*hg
  apply offset_of_fourth hb _ (fun h => hp (by rw [sub_eq_zero.mp h,norm_one]))
  unfold Touch at ht
  linear_combination hr + (1-y*z*(conj p)^2)*hx + y*z*(conj p+2-p)*ht

end Polar

end Directions
