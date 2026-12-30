/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.BothCert

/-!
# Elimination when both diagonal signs occur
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

theorem root_test (hs : s≠0) (hs' : s+1≠0) (hf : four s q d=0)
    (hd : d^2+(s+1)*d+s+q=0) (ht : psi s q=0) :
    (s^5+s^2+1=0 ∧ q=s^2+s ∧ d=s^4+s^2) ∨
    (s^5+s^3+s^2+s+1=0 ∧ q=s^4) := by
  have h₁ : (s+1)^3*d=(s+1)^2*s+s^2*q := by unfold four at hf;grind
  have h₂ : s^4*q^2+(s+1)^4*q+s^2*(s+1)^4=0 := by
    clear hf ht
    grind
  clear hd hf
  unfold psi at ht
  have h₃ : (s^6+1)*q=s^16+s^2 := by
    clear h₁
    grind
  have h₄ : ((s^5+s^2+1)*(s^5+s^3+s^2+s+1))^2=0 := by
    apply (mul_eq_zero.mp (show s^8*(s+1)^4*_=0 from ?_)).resolve_left
      (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs'))
    clear h₁
    grind
  rcases mul_eq_zero.mp (sq_eq_zero_iff.mp h₄) with hx|hx
  · have hq : q=s^2+s := by clear h₁ h₂ ht;grind
    exact Or.inl ⟨hx,hq,by rw [hq] at h₁;clear h₂ ht h₃;grind⟩
  exact Or.inr ⟨hx,by clear h₁ h₂ ht;grind⟩

theorem both_shape (hs : s≠0) (hs' : s+1≠0) (hn : q≠0)
    (hu : q=U^2+U) (hf : four s q d=0)
    (hd : d=0 ∨ d^2+(s+1)*d+s+q=0) (ht : psi s q=0)
    (h₁ : posThird s ((s+1)*U)=negThird s ((s+1)*(U+s^2)))
    (h₂ : posThird s ((s+1)*U)=third s (d+U)) :
    d=0 ∧ q=s+1 ∧ s^4+s+1=0 := by
  rcases hd with h|h
  · have hq : q=s+1 := by
      rw [h,four,zero_pow (by decide),zero_pow (by decide)] at hf
      grind
    refine ⟨h,hq,?_⟩
    rw [hq,psi] at ht
    have hr : (s^4+s+1)*(s^6+s^4+s^3+s+1)=0 := by
      apply (mul_eq_zero.mp (show (s+1)^2*_=0 from ?_)).resolve_left (pow_ne_zero _ hs')
      clear hu hf h₁ h₂
      grind
    exact (mul_eq_zero.mp hr).resolve_right (fun e => both_cert₁ e (hu.symm.trans hq) h₁)
  rcases root_test hs hs' hf h ht with ⟨ha,hb,rfl⟩|⟨ha,hb⟩
  · exact (both_cert₂ ha (hu.symm.trans hb) h₂).elim
  exact (both_cert₃ ha (hu.symm.trans hb) h₁).elim

theorem both_zero (hs : s≠0) (hs' : s+1≠0) (hn : invariant s P≠0)
    (hf : quartic s b=(s+1)*P) (hd : twiced s b=diag s P)
    (ht : test s P=0)
    (h₁ : posThird s P=negThird s (P+s^2*(s+1)))
    (h₂ : posThird s P=third s b) :
    b^2+b=s+1 ∧ s^4+s+1=0 := by
  let U := P/(s+1)
  let q := U^2+U
  have hU : P=(s+1)*U := (mul_div_cancel₀ _ hs').symm
  have hi : invariant s P=(s+1)^2*q := by unfold invariant q;rw [hU];ring
  have hq : q≠0 := fun h => hn (by rw [hi,h,mul_zero])
  have hg := moved_four hU (show q=U^2+U from rfl) hf
  have hk : b+U=0 ∨ (b+U)^2+(s+1)*(b+U)+s+q=0 := by
    have hh : shift s P b=(s+1)*(b+U) := by unfold shift;rw [hU];ring
    rcases alternative hs hf hd with h|h
    · rw [hh] at h
      exact Or.inl ((mul_eq_zero.mp h).resolve_left hs')
    right
    apply (mul_eq_zero.mp (show (s+1)^2*_=0 from ?_)).resolve_left (pow_ne_zero _ hs')
    unfold quadratic at h
    rw [hh,hi] at h
    linear_combination h
  have ht' : psi s q=0 := by unfold test at ht;rw [hi] at ht;unfold psi;linear_combination ht
  have hf' : posThird s ((s+1)*U)=negThird s ((s+1)*(U+s^2)) := by
    rw [←hU,h₁,hU]
    congr 1
    ring
  have hd' : posThird s ((s+1)*U)=third s (b+U+U) := by
    rw [←hU,h₂,show b+U+U=b by grind]
  obtain ⟨h,hq',hl⟩ := both_shape hs hs' hq rfl hg hk ht' hf' hd'
  exact ⟨by unfold q at hq';grind,hl⟩

end Witt

end Cotangent
