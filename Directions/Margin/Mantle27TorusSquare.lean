module

public import Directions.Margin.Mantle27TorusParity

/-!
# The quadratic power test with exact elimination degree
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

def sqE (A : Frame) (G : Probe) :=
  C A.F.f^2*G.U.comp (X^2)-C A.F.d^2*G.W.comp (X^2)

def sqN (A : Frame) (G : Probe) :=
  A.F.P*(C A.F.f*A.sqD G+C A.F.d*A.F.P^2*A.sqE G)

def sqResult (A : Frame) (G : Probe) :=
  (C A.F.f*A.sqD G+C A.F.d*A.F.P^2*A.sqE G)^2-A.F.J^2*A.sqE G*A.sqD G

theorem sq_identity (A : Frame) (G : Probe) :
    A.F.poly (A.sqN G) (A.F.J*A.sqD G) = C A.F.d*A.F.P^3 * A.sqResult G := by
  unfold Fibre.poly sqN sqResult
  ring

theorem sq_degree (hv : G.Valid A.R.natDegree) :
    (A.sqResult G).natDegree ≤ 2*A.price := by
  have h₁ := hv.du
  have h₂ := hv.dv
  have h₃ := hv.dw
  have h₄ := A.F.dp
  have h₅ := A.F.dj
  have hd : (A.sqD G).natDegree ≤ 2*A.R.natDegree+4 := by
    unfold sqD
    compute_degree
    simp only [natDegree_comp,natDegree_X_pow]
    omega
  have he : (A.sqE G).natDegree ≤ 2*A.R.natDegree := by
    unfold sqE
    compute_degree
    simp only [natDegree_comp,natDegree_X_pow]
    omega
  unfold sqResult price
  compute_degree
  omega

theorem sq_relation (he : A.F.Holds x y) (hg : G.Holds A.r (x^2) (y^2)) :
    (A.sqD G).eval x * y^2 = (A.F.P.eval x)^2 * (A.sqE G).eval x := by
  unfold Fibre.Holds at he
  unfold Probe.Holds at hg
  simp only [sqD,sqE,eval_add,eval_pow,eval_sub,eval_mul,eval_C,eval_comp,eval_X,
    eval_ofNat,valP]
  rw [← pow_mul,mul_comm 2,pow_mul] at hg
  rw [valP] at he
  linear_combination A.F.d^2*(A.R.eval x)^2*hg-
    G.U.eval (x^2)*(A.F.d*(x^A.r*A.R.eval x)*y^2+A.F.f*(x^A.r*A.R.eval x)+
      A.F.J.eval x*y)*he

theorem sq_pair (he : A.F.Holds x y) (hg : G.Holds A.r (x^2) (y^2)) :
    (A.F.J*A.sqD G).eval x*y = (A.sqN G).eval x := by
  have ht := sq_relation he hg
  unfold Fibre.Holds at he
  simp only [sqN,eval_mul,eval_C,eval_add,eval_pow]
  linear_combination A.F.d*A.F.P.eval x*ht-(A.sqD G).eval x*he

theorem square (hv : G.Valid A.R.natDegree) (hn : ¬ A.F.Splits)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hx : ∀ p ∈ S, p.1 ≠ 0)
    (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hs : Free S Prod.fst Prod.snd A.F.Holds)
    (hg : ∀ p ∈ S, G.Holds A.r (p.1^2) (p.2^2)) :
    S.card ≤ 2*A.price := by
  by_contra! hc
  have hz : A.sqResult G = 0 := by
    by_contra hr
    have ht (p) (hp : p ∈ S) : eval p.1 (C A.F.d*A.F.P^3) ≠ 0 := by
      rw [eval_mul,eval_C,eval_pow]
      exact mul_ne_zero A.F.hd (pow_ne_zero 3 (Fibre.val_ne (he p hp) (hy p hp)))
    exact hc.not_ge ((Fibre.resultant_bound hr (A.sq_identity G) he hy ht
      (fun p hp => sq_pair (he p hp) (hg p hp))).trans (sq_degree hv))
  have hr := A.sq_identity G
  rw [hz,mul_zero] at hr
  have hD := (mul_eq_zero.mp (zero_root hn hr).1).resolve_left A.F.hj
  exact sign_contradiction hv he hx hy hc hs hD

end Frame
end Directions.Biquad
