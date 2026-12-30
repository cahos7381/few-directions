/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCrossRed

/-!
# Two signed squarings force a hexagon in the residue field
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {K : Type*} [Field K] {a b c d e f : K}

theorem cubic (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h : Ratio a b c d (a^2) (b^2) (c^2) (-d^2)) :
    d^3-(a+b+c)*d^2-(a*b+a*c+b*c)*d+a*b*c=0 := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbc))
    (sub_ne_zero.mpr hab))
  unfold Ratio at h
  linear_combination h

def Trio (a b c : K) : Prop := a≠b ∧ a≠c ∧ b≠c

def Signed (a b c d e f : K) : Prop :=
  Ratio a b c d (a^2) (b^2) (c^2) (-d^2) ∧
  Ratio a b c e (a^2) (b^2) (c^2) (-e^2) ∧
  Ratio a b c f (a^2) (b^2) (c^2) (-f^2)

theorem Signed.vieta (h : Signed a b c d e f) (hp : Trio a b c) (hn : Trio d e f) :
    a+b+c=d+e+f ∧ a*b+a*c+b*c= -(d*e+d*f+e*f) ∧ a*b*c= -(d*e*f) := by
  have hd := cubic hp.1 hp.2.1 hp.2.2 h.1
  have he := cubic hp.1 hp.2.1 hp.2.2 h.2.1
  have hf := cubic hp.1 hp.2.1 hp.2.2 h.2.2
  have h₁ : d^2+d*e+e^2-(a+b+c)*(d+e)-(a*b+a*c+b*c)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn.1)
    linear_combination hd - he
  have h₂ : d^2+d*f+f^2-(a+b+c)*(d+f)-(a*b+a*c+b*c)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn.2.1)
    linear_combination hd - hf
  have hs : a+b+c=d+e+f := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn.2.2)
    linear_combination h₂ - h₁
  have ht : a*b+a*c+b*c= -(d*e+d*f+e*f) := by
    linear_combination -h₁ - (d+e)*hs
  refine ⟨hs,ht,?_⟩
  linear_combination hd + d^2*hs + d*ht

theorem hexagon (h₂ : (2 : K)≠0) (hp : Trio a b c) (hn : Trio d e f)
    (hp' : Trio (a^2) (b^2) (c^2)) (hn' : Trio (-d^2) (-e^2) (-f^2))
    (h : Signed a b c d e f) (h' : Signed (a^2) (b^2) (c^2) (-d^2) (-e^2) (-f^2)) :
    b^3=a^3 ∧ c^3=a^3 ∧ d^3= -a^3 ∧ e^3= -a^3 ∧ f^3= -a^3 := by
  obtain ⟨hs,ht,hu⟩ := h.vieta hp hn
  obtain ⟨hs',ht',_⟩ := h'.vieta hp' hn'
  have h₁ : a+b+c=0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ h₂
    linear_combination (a+b+c+(d+e+f))*hs + 2*ht + hs'
  have h₁' : d+e+f=0 := hs.symm.trans h₁
  have h₃ : a*b+a*c+b*c=0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ h₂
    linear_combination (a*b+a*c+b*c-(d*e+d*f+e*f))*ht +
      ht' + 2*a*b*c*h₁ + 2*d*e*f*h₁'
  have h₃' : d*e+d*f+e*f=0 := by linear_combination ht - h₃
  have h₄ : a^3=a*b*c := by linear_combination a^2*h₁ - a*h₃
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination b^2*h₁ - b*h₃ - h₄
  · linear_combination c^2*h₁ - c*h₃ - h₄
  · linear_combination d^2*h₁' - d*h₃' + h₄ + hu
  · linear_combination e^2*h₁' - e*h₃' + h₄ + hu
  · linear_combination f^2*h₁' - f*h₃' + h₄ + hu

end Residue
end HalfFan

end Directions.BandGap.Lift

