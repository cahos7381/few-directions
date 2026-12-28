module

public import Directions.Margin.Mantle27TorusRefine

/-!
# At most four points for a single sign flip
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {a b c d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

theorem rectangle_data
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hne : b ≠ 0 ∨ e ≠ 0) :
    ∃ A : Frame, A.r = 0 ∧ A.R = C a*X^2+C b*X+C c ∧ A.R.eval 0 ≠ 0 ∧
      A.Rigid ∧ A.price = 8 ∧
      ∀ x y, A.F.Holds x y ↔ (a*x^2+b*x+c)*(d*y^2+e*y+f) = D*x*y := by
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
  refine ⟨A,rfl,rfl,hp0,hr,hprice,?_⟩
  intro x y
  simp only [A,F,Fibre.Holds,J,P,eval_mul,eval_sub,eval_add,eval_X,eval_C,eval_pow]
  constructor
  · intro h
    linear_combination h
  intro h
  linear_combination h

theorem fibre_pair_count {F : Fibre}
    (he : ∀ p ∈ S, F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0) :
    S.card ≤ (S.image Prod.fst).card*2 := by
  rw [card_eq_sum_card_image Prod.fst S]
  rw [← Finset.sum_const_nat (s:=S.image Prod.fst) (f:=fun _ => 2) (m:=2) (by simp)]
  apply sum_le_sum
  intro x _
  exact Fibre.fibre_bound x (fun p hp => he p (mem_filter.mp hp).1)
    (fun p hp => hy p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)

theorem flip_axis (ha : a ≠ 0) (hD : D ≠ 0)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : (a*x^2+b*x+c)*(d*y^2+e*y+f) = D*x*y)
    (hf : (a*(-x)^2+b*(-x)+c)*(d*y^2+e*y+f) = D*(-x)*y) :
    x^2 = -c/a := by
  have hq : d*y^2+e*y+f ≠ 0 := right_ne_zero_of_mul
    (he.trans_ne (mul_ne_zero (mul_ne_zero hD hx) hy))
  apply (eq_div_iff ha).mpr
  apply mul_right_cancel₀ hq
  linear_combination he/2+hf/2

theorem one_axis_card
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hne : b ≠ 0 ∨ e ≠ 0)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (he : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2)
    (hg : ∀ p ∈ S, (a*(-p.1)^2+b*(-p.1)+c)*(d*p.2^2+e*p.2+f) = D*(-p.1)*p.2) :
    S.card ≤ 4 := by
  obtain ⟨A,_,_,_,_,_,h₁⟩ := rectangle_data ha hc hd hf hD hne
  have h₂ : (S.image Prod.fst).card ≤ 2 := by
    apply Form.line_zero (x:=id) (a:=a) (b:=c) ha (by decide : 0 < 2)
      (fun _ _ _ _ h => h)
    intro x hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    change a*p.1^2+c = 0
    have ht := flip_axis ha hD (hx p hp) (hy p hp) (he p hp) (hg p hp)
    rw [ht,mul_div_cancel₀ _ ha,neg_add_cancel]
  exact (fibre_pair_count (F:=A.F) (fun p hp => (h₁ _ _).mpr (he p hp)) hy).trans (by omega)

theorem second_axis_card
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hne : b ≠ 0 ∨ e ≠ 0)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (he : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2)
    (hg : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*(-p.2)^2+e*(-p.2)+f) = D*p.1*(-p.2)) :
    S.card ≤ 4 := by
  rw [← card_image_of_injective S (Equiv.prodComm ℂ ℂ).injective]
  apply one_axis_card hd hf ha hc hD hne.symm
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hy q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hx q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    change (d*q.2^2+e*q.2+f)*(a*q.1^2+b*q.1+c) = D*q.2*q.1
    rw [mul_comm,he q hq,mul_right_comm]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  change (d*(-q.2)^2+e*(-q.2)+f)*(a*q.1^2+b*q.1+c) = D*(-q.2)*q.1
  rw [mul_comm,hg q hq,mul_right_comm]

end Directions.Biquad
