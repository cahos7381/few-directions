module

public import Directions.Margin.Mantle27TorusSign

/-!
# The full rectangle case
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {a b c d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

theorem cop_X {a b c : ℂ} (hc : c ≠ 0) :
    IsCoprime (X : ℂ[X]) (C a*X^2+C b*X+C c) := by
  rw [show C a*X^2+C b*X+C c = C c+(C a*X+C b)*X by ring]
  exact (Fibre.coprime_constant _ hc).add_mul_right_right _

/-- The non-symmetric equation has a full rectangle of exponent differences. -/
theorem rectangle_bound (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hne : b ≠ 0 ∨ e ≠ 0) (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 88 := by
  let P := C a*X^2+C b*X+C c
  let J := C D*X-C e*P
  have hP : P.natDegree = 2 := natDegree_quadratic ha
  have hp0 : P.eval 0 ≠ 0 := by simp [P,hc]
  have hp : P ≠ 0 := fun h => hp0 (by rw [h,eval_zero])
  have hj : J ≠ 0 := by
    intro hz
    have h₁ := congrArg (eval 0) hz
    simp [J,P,hc] at h₁
    have h₂ := congrArg (eval 1) hz
    simp [J,h₁,hD] at h₂
  have hcop : IsCoprime P J := by
    rw [show J = C D*X + (-C e)*P by unfold J;ring]
    exact ((Fibre.coprime_constant P hD).mul_right (cop_X hc).symm).add_mul_right_right _
  have hdeg : J.natDegree ≤ 2 := by unfold J; compute_degree; omega
  let F : Fibre := ⟨d,f,P,J,hd,hf,hp,hj,hcop,by omega,by omega,hdeg,.inl hp0⟩
  let A : Frame := ⟨F,0,P,by simp [F]⟩
  have hr : A.Rigid := by
    intro s t hs ht hg
    obtain ⟨h₁,h₂⟩ := Frame.sign_eval hp0 hs ht hg
    change ∀ x, P.eval (s*x) = P.eval x at h₁
    change ∀ x, t*J.eval (s*x) = s^0*J.eval x at h₂
    have hb : b*(s-1) = 0 := by
      have h := h₁ 1
      simp only [P,eval_add,eval_mul,eval_pow,eval_C,eval_X,mul_one,one_pow,
        Frame.sq_sign hs] at h
      linear_combination h
    have he : e*(t-1) = 0 := by
      have h := h₂ 0
      simp only [J,P,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,mul_zero,
        zero_pow (by decide : 2 ≠ 0),zero_add,pow_zero] at h
      apply mul_right_cancel₀ hc
      linear_combination -h
    have hst : t*s = 1 := by
      have h := h₂ 1
      simp only [J,eval_sub,eval_mul,eval_C,eval_X,mul_one,pow_zero] at h
      rw [show P.eval s = P.eval 1 by simpa using h₁ 1] at h
      apply mul_left_cancel₀ hD
      linear_combination h + P.eval 1 * he
    rcases hne with hb'|he'
    · have hs' := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hb')
      exact ⟨hs',by simpa [hs'] using hst⟩
    have ht' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left he')
    exact ⟨by simpa [ht'] using hst,ht'⟩
  have hprice : A.price = 8 := by change 2*P.natDegree+4 = 8; rw [hP]
  have hev : ∀ p ∈ S, A.F.Holds p.1 p.2 := by
    intro p hp
    simp only [A,F,Fibre.Holds,J,P,eval_mul,eval_sub,eval_add,eval_X,eval_C,eval_pow]
    linear_combination hPQ p hp
  exact (Frame.torsion_bound hh hp0 hr hev hArc).trans (by rw [hprice])

end Directions.Biquad
