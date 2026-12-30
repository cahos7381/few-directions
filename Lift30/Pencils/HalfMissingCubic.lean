/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfFive

/-!
# A five-point expansion completes to a residual hexagon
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

def PartialSigned (a b c d e : K) : Prop :=
  Ratio a b c d (a^2) (b^2) (c^2) (-d^2) ∧
  Ratio a b c e (a^2) (b^2) (c^2) (-e^2)

theorem PartialSigned.vieta (h : PartialSigned a b c d e) (hp : Trio a b c) (hn : d≠e)
    (hf : a+b+c=d+e+f) :
    a*b+a*c+b*c= -(d*e+d*f+e*f) ∧ a*b*c= -(d*e*f) := by
  have hd := cubic hp.1 hp.2.1 hp.2.2 h.1
  have he := cubic hp.1 hp.2.1 hp.2.2 h.2
  have h₁ : d^2+d*e+e^2-(a+b+c)*(d+e)-(a*b+a*c+b*c)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hd - he
  have ht : a*b+a*c+b*c= -(d*e+d*f+e*f) := by
    linear_combination -h₁ - (d+e)*hf
  refine ⟨ht,?_⟩
  linear_combination hd + d^2*hf + d*ht

theorem partial_hexagon (h₂ : (2 : K)≠0) (hp : Trio a b c) (hn : d≠e)
    (hp' : Trio (a^2) (b^2) (c^2)) (hn' : -d^2≠ -e^2) (hd : d≠0) (he : e≠0)
    (h : PartialSigned a b c d e) (h' : PartialSigned (a^2) (b^2) (c^2) (-d^2) (-e^2)) :
    b^3=a^3 ∧ c^3=a^3 ∧ d^3= -a^3 ∧ e^3= -a^3 := by
  let f := (a+b+c)-(d+e)
  let g := (a^2+b^2+c^2)-(-d^2+ -e^2)
  have hs : a+b+c=d+e+f := by unfold f;ring
  have hg : a^2+b^2+c^2= -d^2+ -e^2+g := by unfold g;ring
  obtain ⟨ht,hu⟩ := h.vieta hp hn hs
  obtain ⟨htg,hug⟩ := h'.vieta hp' hn' hg
  have hfg : g= -f^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hd he))
    linear_combination hug - (a*b*c-d*e*f)*hu
  rw [hfg] at hg htg
  have h₁ : a+b+c=0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ h₂
    linear_combination (a+b+c+(d+e+f))*hs + 2*ht + hg
  have h₁' : d+e+f=0 := hs.symm.trans h₁
  have h₃ : a*b+a*c+b*c=0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ h₂
    linear_combination (a*b+a*c+b*c-(d*e+d*f+e*f))*ht +
      htg + 2*a*b*c*h₁ + 2*d*e*f*h₁'
  have h₃' : d*e+d*f+e*f=0 := by linear_combination ht - h₃
  have h₄ : a^3=a*b*c := by linear_combination a^2*h₁ - a*h₃
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination b^2*h₁ - b*h₃ - h₄
  · linear_combination c^2*h₁ - c*h₃ - h₄
  · linear_combination d^2*h₁' - d*h₃' + h₄ + hu
  · linear_combination e^2*h₁' - e*h₃' + h₄ + hu

end Residue
end HalfFan

end Directions.BandGap.Lift

