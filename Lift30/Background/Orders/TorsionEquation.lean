module

public import Directions.Margin.TorsionSample

/-!
# Equations of the double fan and proportionality in the linear test
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

open Polynomial

structure Equation where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ
  g : ℂ

namespace Equation

def Holds (E : Equation) (x y : ℂ) : Prop :=
  (E.a*x+E.b)*y^2 + (E.c*x^2+E.d*x+E.e)*y = E.f*x^2+E.g*x

def U (E : Equation) (x : ℂ[X]) := C E.a*x+C E.b
def V (E : Equation) (x : ℂ[X]) := C E.c*x^2+C E.d*x+C E.e
def W (E : Equation) (x : ℂ[X]) := C E.f*x^2+C E.g*x

def scale (E : Equation) (u v : ℂ) : Equation :=
  ⟨E.a*u*v^2,E.b*v^2,E.c*u^2*v,E.d*u*v,E.e*v,E.f*u^2,E.g*u⟩

variable {p q u v t w : ℂ} {E : Equation}

theorem scale_iff : (E.scale u v).Holds t w ↔ E.Holds (u*t) (v*w) := by
  simp only [Holds,scale]
  ring_nf

theorem proportional (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hb : E.b ≠ 0)
    (h₁ : den p * E.V X - E.U X * mid p q = 0)
    (h₂ : den p * E.W X - E.U X * num p = 0) : ∀ x y, E.Holds x y → rel p q x y := by
  have hd : 1-conj p*p ≠ 0 := sub_ne_zero.mpr
    (Ne.symm (show conj p*p ≠ 1 by rw [mul_comm];exact Polar.off ho))
  have hg : E.g = -(E.f*p) := by
    have he := congrArg (eval p) h₂
    simp [den,num,U,W,hd] at he
    apply mul_left_cancel₀ hp
    linear_combination he
  have hw : E.W X = C E.f * num p := by
    simp only [W,hg,num,map_neg,map_mul]
    ring
  have hu : E.U X = C E.f * den p := by
    rw [hw] at h₂
    apply mul_right_cancel₀ (show num p ≠ 0 from
      mul_ne_zero X_ne_zero (X_sub_C_ne_zero p))
    linear_combination -h₂
  have hv : E.V X = C E.f * mid p q := by
    rw [hu] at h₁
    apply mul_left_cancel₀ (den_ne p)
    linear_combination h₁
  have hf : E.f ≠ 0 := by
    have h := congrArg (eval 0) hu
    simp [U,den] at h
    exact h.symm.trans_ne hb
  intro x y h
  have hA := congrArg (eval x) hu
  have hB := congrArg (eval x) hv
  have hC := congrArg (eval x) hw
  simp only [U,V,W,mid,den,num,eval_sub,eval_add,eval_C,eval_mul,eval_one,eval_X,eval_pow] at hA hB hC
  unfold rel
  apply mul_left_cancel₀ hf
  unfold Holds at h
  linear_combination h - y^2*hA - y*hB + hC

theorem linear {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {h : ℕ}
    (a : Sample T x y p q h) (hb : E.b ≠ 0) (hs : ¬ Splits p q) (ht : 12 < T.card)
    (hg : ∀ i ∈ T, E.Holds (x i) (y i)) : ∀ x y, E.Holds x y → rel p q x y := by
  let D := den p * E.V X - E.U X * mid p q
  let N := den p * E.W X - E.U X * num p
  have hn : N.natDegree ≤ 8 := by unfold N den num U W;compute_degree;decide
  have he (i) (hi : i ∈ T) : D.eval (x i)*y i = N.eval (x i) := by
    have hf := a.eqn i hi
    have h' := hg i hi
    unfold Holds at h'
    unfold rel at hf
    simp only [D,N,den,num,mid,U,V,W,eval_mul,eval_add,eval_sub,eval_pow,eval_one,eval_C,eval_X]
    linear_combination (1-conj p*x i)*h'-(E.a*x i+E.b)*hf
  by_cases hD : D = 0
  · apply proportional a.nz a.off hb hD
    apply vanish N a.fst (hn.trans_lt (by omega))
    intro i h
    rw [←he i h,hD,eval_zero,zero_mul]
  apply False.elim
  apply hs
  refine ⟨N,D,hD,?_⟩
  have hd : (poly p q N D).natDegree ≤ 12 := by
    unfold poly N D mid den num U V W
    compute_degree
    decide
  apply vanish _ a.fst (hd.trans_lt ht)
  intro i h
  have h₁ := a.eqn i h
  unfold rel at h₁
  simp only [poly,mid,num,den,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_one,eval_X,←he i h]
  linear_combination (eval (x i) D)^2*h₁

theorem square_ne (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hb : E.b ≠ 0) :
    den p^2 * E.W (X^2) + E.U (X^2) * num p^2 ≠ 0 := by
  intro h
  let Q := den p^2 * (C E.f * X^2 + C E.g) + E.U (X^2) * (X-C p)^2
  have he : Q = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 X_ne_zero)
    unfold Q
    unfold W num at h
    linear_combination h
  have h₁ := congrArg (eval 0) he
  have h₂ := congrArg (fun P : ℂ[X] => eval 0 (derivative P)) he
  simp [Q,den,U,derivative_mul,derivative_pow] at h₁ h₂
  apply mul_ne_zero (mul_ne_zero hp hb) (sub_ne_zero.mpr (Polar.off ho))
  linear_combination conj p*h₁+h₂/2

end Equation

end Torsion

end Directions
