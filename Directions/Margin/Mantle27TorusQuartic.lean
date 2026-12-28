module

public import Directions.Margin.Mantle27TorusIntegral

/-!
# Sign-indexed quartic tests with common coefficients
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable (Q : Quad) {m : ℕ} {s t x y : ℂ} {S : Finset (ℂ × ℂ)}

def QuarticLaw (Q : Quad) (m : ℕ) (S : Finset (ℂ × ℂ)) (a b c : ℂ) : Prop :=
  ∀ p ∈ S, P (p.1^(m+2)) * (p.2^m*a*p.2^4+b*p.2^2+p.2^m*c) = p.2^2 ∧
    Q.Holds p.1 p.2

theorem quartic (hm : Odd m) (hx : ∀ p ∈ S, Sign (p.1^m)) (hy : ∀ p ∈ S, Sign (p.2^m))
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    ∃ a b c : ℂ, Q.QuarticLaw m S a b c := by
  obtain ⟨F⟩ := Frobenius.exists_frob hm
  refine ⟨F.φ Q.d,F.φ Q.e,F.φ Q.f,?_⟩
  intro p hp
  refine ⟨?_,he p hp⟩
  have ht := movedQ_rel hm F.one F.root (hx p hp) (hy p hp) rfl
    (show P p.1*Q.poly.eval p.2=p.2 from he p hp)
  have hk : Probe.moved F.φ Q.poly =
      C (F.φ Q.d)*X^2+C (F.φ Q.e)*X+C (F.φ Q.f) := by
    rw [Probe.moved,Q.poly_degree]
    simp [poly,sum_range_succ,coeff_X,coeff_C]
    ring
  rw [movedQ,hk] at ht
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_pow,eval_X] at ht
  linear_combination ht - P (p.1^(m+2))*p.2^m*F.φ Q.d*p.2^4*
    (Frame.sq_sign (hy p hp)) - P (p.1^(m+2))*F.φ Q.e*p.2^2*(Frame.sq_sign (hy p hp))

def quarticTest (a b c s t : ℂ) : ℂ[X] :=
  C (4:ℂ)⁻¹ * (C (t*a)*X^4+C b*X^2+C (t*c)-C s*Q.poly^2)

theorem quarticTest_degree (a b c s t : ℂ) :
    (Q.quarticTest a b c s t).natDegree ≤ 4 := by
  have ht := Q.poly_degree
  unfold quarticTest
  compute_degree
  omega

theorem quarticTest_eval (a b c s t y : ℂ) :
    (Q.quarticTest a b c s t).eval y =
    (t*a*y^4+b*y^2+t*c-s*(Q.poly.eval y)^2)/4 := by
  simp only [quarticTest,eval_mul,eval_C,eval_add,eval_sub,eval_pow,eval_X]
  ring

variable {a b c : ℂ}

theorem test_mem (hm : Odd m) (hi : Q.Integral)
    (hx : Sign (x^m)) (hy : Sign (y^m)) (he : Q.Holds x y)
    (hr : P (x^(m+2)) * (y^m*a*y^4+b*y^2+y^m*c) = y^2) :
    (Q.quarticTest a b c (x^m) (y^m)).eval y ∈ O := by
  have hu := signed_mem hm.pos rfl hy
  have hq := hi y hu.1
  have hn := left_ne_zero_of_mul (he.trans_ne hu.2.2)
  have hp : (P x)⁻¹ ∈ O := by
    have ht := O.mul_mem hq hu.2.1
    rw [show y⁻¹ = (P x*Q.poly.eval y)⁻¹ by rw [show P x*Q.poly.eval y=y from he],
      mul_inv_rev,mul_inv_cancel_left₀ (right_ne_zero_of_mul (he.trans_ne hu.2.2))] at ht
    exact ht
  have hp' := P_next hm hx hn hp
  have hn' := left_ne_zero_of_mul (hr.trans_ne (pow_ne_zero 2 hu.2.2))
  have ht : (Q.quarticTest a b c (x^m) (y^m)).eval y =
      ((P x)^2-x^m*P (x^(m+2)))/4*(Q.poly.eval y)^2*(P (x^(m+2)))⁻¹ := by
    rw [quarticTest_eval]
    apply mul_right_cancel₀ hn'
    rw [mul_assoc _ (P (x^(m+2)))⁻¹ _,inv_mul_cancel₀ hn',mul_one]
    unfold Holds at he
    have hh := congrArg (fun z : ℂ => z^2) he
    change (P x * Q.poly.eval y)^2 = y^2 at hh
    linear_combination hr/4-hh/4
  rw [ht]
  exact O.mul_mem (O.mul_mem (P_congr hm hx) (O.pow_mem hq _)) hp'

theorem test_absent {s t : ℂ} (h : (Q.quarticTest a b c s t).eval y ∈ O)
    (hs : Sign s) (hi : (Q.poly.eval y)⁻¹ ∈ O) (hn : Q.poly.eval y ≠ 0) :
    (Q.quarticTest a b c (-s) t).eval y ∉ O := by
  intro h'
  have hs' : s ∈ O := by rcases hs with rfl|rfl <;> simp
  apply half_not_mem
  convert O.mul_mem (O.mul_mem (O.sub_mem h' h) hs') (O.pow_mem hi 2) using 1
  rw [quarticTest_eval,quarticTest_eval]
  field_simp
  rcases hs with rfl|rfl <;> ring

end Dyadic.Quad

end Directions.Biquad
