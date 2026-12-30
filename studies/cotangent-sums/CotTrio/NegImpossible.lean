/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.NegRoots
public import CotTrio.NegCert

/-!
# The negative diagonal cannot accompany two mixed lines
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a b c d e f s r q U T J P : κ}

theorem negative_test (hs : s+1≠0) (hr : theta s r=0) (ho : obstruction s r=0)
    (hq : (U^2+U)*(r+s+1)^2=(s+1)^2)
    (ht : (s+1)*(b*(b+r))=(s+1)*(s+r^2)+r*(U^2+U))
    (hh : third s (b+U)=third s (b+r+U)) : False := by
  rcases negative_distance hs hr ho with ⟨hx,rfl⟩|⟨hx,rfl⟩|⟨hx,rfl⟩
  · clear hs hr ho
    unfold pent at hx
    have hq' : U^2+U=s^3+s := by grind
    have ht' : b^2+(s^2+s+1)*b=s^2+1 := by grind
    exact negative_residue₁ hx hq' ht' (by rw [←hh.symm];congr 2;ring)
  · clear hs hr ho
    unfold pent at hx
    have hq' : U^2+U=s^3+s+1 := by grind
    have ht' : b^2+(s^3+s^2)*b=s := by grind
    exact negative_residue₂ hx hq' ht' (by rw [←hh.symm];congr 2;ring)
  clear hs hr ho
  unfold septic at hx
  have hq' : U^2+U=s^5+s^4+s^3+s^2 := by
    have hw : s^5+s+1≠0 := by clear hq ht hh;grind
    apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    rw [hq]
    clear hq ht hh hw
    grind
  have ht' : b^2+s^5*b=s^6+s^3+s^2+s := by
    rw [hq'] at ht
    clear hq hq' hh
    grind
  exact negative_residue₃ hx hq' ht' hh

theorem negative_coincidence (hs : s≠0) (hs' : s+1≠0)
    (ha : b≠0) (ha' : b≠1) (hb : c≠0) (hb' : c≠1)
    (he : quartic s b=(s+1)*P) (hf : quartic s c=(s+1)*P)
    (hu : twiced s b=mirror s P) (hv : twiced s c=mirror s P)
    (hw : third s b=third s c) : b=c := by
  by_cases hn : P=0 ∨ P+s+1=0
  · exact third_exclusion hs hs' hn ha ha' hb hb' he hf hu hw
  by_contra hne
  let U := P/(s+1)
  let q := U^2+U
  have hU : P=(s+1)*U := (mul_div_cancel₀ _ hs').symm
  have hq : q≠0 := by
    have h : q=U*(U+1) := by unfold q;ring
    rw [h]
    apply mul_ne_zero
    · exact div_ne_zero (not_or.mp hn).1 hs'
    intro ho
    exact (not_or.mp hn).2 (by grind)
  have he' := moved_four hU (show q=U^2+U from rfl) he
  have hu' := moved_depth hs' hU (show q=U^2+U from rfl) he hu
  have hv' := moved_depth hs' hU (show q=U^2+U from rfl) hf hv
  let r := b+U+(c+U)
  have hr : theta s r=0 := by
    rw [show r=b+c by unfold r;grind]
    exact quartic_pair hne (he.trans hf.symm)
  obtain ⟨h₁,h₂,h₃⟩ := shifted_pair (show b+U≠c+U by exact mt add_right_cancel hne)
    hr he' hu' hv' hs
  have hd := product_equation h₁ h₂ hr hq
  have ho := product_obstruction hs' h₁ h₃ hd
  exact negative_test (b:=b+U) hs' hr ho hd
    (by rw [show b+U+r=c+U by unfold r;grind];exact h₁)
    (by rw [show b+U+U=b by grind,show b+U+r+U=c by unfold r;grind];exact hw)

end Witt

end Cotangent
