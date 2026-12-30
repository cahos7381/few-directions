module

public import Lift30.Background.Orders.TorsionEquation

/-!
# The squared substitution on the double fan
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

open Polynomial Equation

variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {p q : ℂ} {h : ℕ} {E : Equation}

theorem Equation.squared (a : Sample T x y p q h) (hb : E.b ≠ 0) (hs : ¬ Splits p q)
    (hg : ∀ i ∈ T, E.Holds (x i^2) (y i^2)) : T.card ≤ 12 := by
  let L := den p^2 * E.V (X^2) + E.U (X^2) * (2*den p*num p+mid p q^2)
  let M := den p^2 * E.W (X^2) + E.U (X^2) * num p^2
  have hm : M.natDegree ≤ 6 := by unfold M den num U W;compute_degree
  have he (i) (hi : i ∈ T) : L.eval (x i)*y i^2 = M.eval (x i) := by
    have hf := a.eqn i hi
    have h' := hg i hi
    unfold Holds at h'
    unfold rel at hf
    simp only [L,M,mid,den,num,U,V,W,eval_mul,eval_add,eval_sub,eval_pow,eval_one,eval_C,eval_X,
      eval_ofNat]
    linear_combination (1-conj p*x i)^2*h'-(E.a*x i^2+E.b)*
      ((1-conj p*x i)*y i^2-x i*(x i-p)-(conj q*(x i*(x i-p))-q*(1-conj p*x i))*y i)*hf
  by_cases hL : L = 0
  · by_contra! ht
    apply square_ne a.nz a.off hb
    apply vanish M a.fst (hm.trans_lt (by omega))
    intro i h
    rw [←he i h,hL,eval_zero,zero_mul]
  let D := L*mid p q
  let N := L*num p-den p*M
  have hD : D ≠ 0 := by
    apply mul_ne_zero hL
    intro h
    have ht := congrArg (eval 0) h
    simp [mid,den,num,a.nz'] at ht
  have hcut (i) (hi : i ∈ T) : D.eval (x i) * y i = N.eval (x i) := by
    have hf := a.eqn i hi
    unfold rel at hf
    simp only [D,N,mid,den,num,eval_mul,eval_sub,eval_one,eval_C,eval_X]
    linear_combination eval (x i) L*hf-(1-conj p*x i)*(he i hi)
  let J := C E.f*X^2+C E.g
  let K := den p^2 * J + E.U (X^2)*(X-C p)^2
  let P := X^2*K^2+L*((X-C p)^2*E.V (X^2)-(2*den p*num p+mid p q^2)*J)
  have hd : P.natDegree ≤ 12 := by
    unfold P K L J mid den num U V
    compute_degree
  have hid : poly p q N D = den p^3 * X^2 * P := by
    unfold poly N D P K M L J W num
    ring
  by_contra! ht
  apply hs
  refine ⟨N,D,hD,?_⟩
  suffices P = 0 by rw [hid,this,mul_zero]
  apply vanish _ a.fst (hd.trans_lt ht)
  intro i hi
  have hv : eval (x i) (poly p q N D) = 0 := by
    have hf := a.eqn i hi
    unfold rel at hf
    simp only [poly,mid,num,den,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_one,eval_X,
      ←hcut i hi]
    linear_combination (eval (x i) D)^2*hf
  have h₁ : eval (x i) (den p) ≠ 0 := by
    simpa [den] using (fan_value (a.arc.left i hi) a.off).1
  rw [hid,eval_mul,eval_mul,eval_pow,eval_pow,eval_X] at hv
  exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (pow_ne_zero _ h₁)
    (pow_ne_zero _ (unit_ne (a.arc.left i hi))))

theorem Equation.test (a : Sample T x y p q h) (hb : E.b ≠ 0) (hs : ¬ Splits p q) :
    Test T x y (rel p q) E.Holds 12 where
  linear u v _ hv _S hS hc hg t w h :=
    Equation.linear (a.sub hS) (E := E.scale u v) (mul_ne_zero hb (pow_ne_zero _ hv)) hs hc
      (fun i hi => scale_iff.mpr (hg i hi)) t w (scale_iff.mpr h)
  square u v _ hv _S hS hg :=
    Equation.squared (a.sub hS) (E := E.scale u v) (mul_ne_zero hb (pow_ne_zero _ hv)) hs
      (fun i hi => scale_iff.mpr (hg i hi))

theorem Equation.moved {e : ℕ} (hh : 0 < h) (hc : e.Coprime h) (hb : E.b ≠ 0) :
    ∃ G : Equation, G.b ≠ 0 ∧
    ∀ x ∈ roots h, ∀ y ∈ roots h, E.Holds x y → G.Holds (x^e) (y^e) := by
  obtain ⟨f,hf,he⟩ := transport hh hc hb
  refine ⟨⟨f E.a,f E.b,f E.c,f E.d,f E.e,f E.f,f E.g⟩,hf.trans_ne one_ne_zero,?_⟩
  intro x hx y hy hxy
  have h : x*(y*(y*E.a))+y*(y*E.b)+(x*(x*(y*E.c))+x*(y*E.d)+y*E.e) =
      x*(x*E.f)+x*E.g := by
    unfold Holds at hxy
    linear_combination hxy
  have ht := congrArg f h
  simp only [map_add,he x hx,he y hy] at ht
  simp only [Holds]
  linear_combination ht

def fanEq (p q : ℂ) : Equation :=
  ⟨-conj p,1,conj q,q*conj p-p*conj q,-q,1,-p⟩

theorem Sample.moves (a : Sample T x y p q h) (hs : ¬ Splits p q) : Moves T x y (rel p q) 12 := by
  intro m e u v hh hc hu hv ht
  have hb : ((fanEq p q).scale u⁻¹ v⁻¹).b ≠ 0 :=
    mul_ne_zero one_ne_zero (pow_ne_zero 2 (inv_ne_zero hv))
  obtain ⟨G,hG,hg⟩ := Equation.moved hh hc hb
  refine ⟨G.Holds,Equation.test a hG hs,?_⟩
  intro i hi
  apply hg _ (ht i hi).1 _ (ht i hi).2
  rw [scale_iff,inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
  have he := a.eqn i hi
  unfold rel at he
  simp only [fanEq,Holds]
  linear_combination he

end Torsion

end Directions
