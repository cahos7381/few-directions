/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Margin.TorsionMobius

/-!
# A product obstruction for two full sign classes of a fractional linear graph
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

open Polynomial in
theorem fourth_product (P : ℂ[X]) (hi : Set.InjOn x ↑S) (hc : S.card = 4)
    (hd : P.natDegree ≤ 4) (hz : ∀ i ∈ S, P.eval (x i) = 0) :
    ∀ z : ℂ, P.eval z = P.coeff 4 * ∏ i ∈ S, (z - x i) := by
  let Q := ∏ i ∈ S, (X - C (x i))
  have hq : Q.natDegree = 4 := (natDegree_finsetProd_X_sub_C_eq_card S x).trans hc
  have hq' : Q.coeff 4 = 1 := by
    rw [← hq, coeff_natDegree]
    exact monic_prod_X_sub_C x S
  let R := P - C (P.coeff 4) * Q
  have hr : R.natDegree < S.card := by
    have h₁ : R.natDegree ≤ 4 := (natDegree_sub_le ..).trans
      (max_le hd ((natDegree_C_mul_le ..).trans hq.le))
    have h₂ : R.coeff 4 = 0 := by simp only [R, coeff_sub, coeff_C_mul, hq', mul_one, sub_self]
    rw [hc]
    by_contra! he
    rw [← h₁.antisymm he, coeff_natDegree] at h₂
    rw [leadingCoeff_eq_zero.mp h₂, natDegree_zero] at he
    omega
  have he : R = 0 := by
    apply vanish R hi hr
    intro i h
    have hz' : Q.eval (x i) = 0 := by
      unfold Q
      rw [eval_prod]
      exact prod_eq_zero h (by simp)
    unfold R
    rw [eval_sub, eval_mul, hz', hz _ h, mul_zero, sub_zero]
  intro z
  have he' : P = C (P.coeff 4) * Q := sub_eq_zero.mp he
  have he'' := congrArg (eval z) he'
  simpa only [Q, eval_mul, eval_C, eval_prod, eval_sub, eval_X] using he''

theorem scale_proper {u v : ℂ} (hf : F.Proper) (hu : u ≠ 0) (hv : v ≠ 0) :
    (F.scale u v).Proper := by
  intro he
  apply hf
  apply mul_left_cancel₀ (mul_ne_zero hu hv)
  simp only [Form.scale] at he
  linear_combination he

theorem scale_mixed {u v : ℂ} (hm : F.Mixed) (hu : u ≠ 0) (hv : v ≠ 0) :
    (F.scale u v).Mixed := by
  simpa [Form.Mixed, Form.scale, hu, hv] using hm

open Polynomial in
theorem full_product (hi : Set.InjOn x ↑S) (hc : S.card = 4)
    (hp : G.Proper) (h₀ : F.Proper) (hm : F.Mixed)
    (hf : ∀ i ∈ S, F.Holds (x i) (y i)) (hg : ∀ i ∈ S, G.Holds (x i^2) (y i^2)) :
    F.a^2*G.c - G.a*F.c^2 ≠ 0 ∧
    F.b^2*G.d - G.b*F.d^2 = (F.a^2*G.c - G.a*F.c^2) * ∏ i ∈ S, x i := by
  let P := (C F.a * X + C F.b)^2*(C G.c * X^2 + C G.d) -
    (C G.a*X^2+C G.b)*(C F.c*X+C F.d)^2
  have hd : P.natDegree ≤ 4 := by unfold P; compute_degree
  have hl : P.coeff 4 = F.a^2*G.c - G.a*F.c^2 := by unfold P; compute_degree!
  have hz : ∀ i ∈ S, P.eval (x i) = 0 := by
    intro i h
    simp only [P, eval_sub, eval_mul, eval_X, eval_add, eval_C, eval_pow]
    have h₁ := hf i h
    have h₂ := hg i h
    unfold Form.Holds at h₁ h₂
    linear_combination (G.a*x i^2+G.b)*((F.a*x i+F.b)*y i+(F.c*x i+F.d))*h₁ -
      (F.a*x i+F.b)^2*h₂
  have he := fourth_product P hi hc hd hz
  rw [hl] at he
  constructor
  · intro h
    have hv (t : ℂ) :
        (F.a*t+F.b)^2*(G.c*t^2+G.d)-(G.a*t^2+G.b)*(F.c*t+F.d)^2 = 0 := by
      simpa [h, P] using he t
    have h₁ : F.a*F.b*G.c-G.a*F.c*F.d = 0 := by
      linear_combination (hv 2 - hv (-2) - 2*hv 1 + 2*hv (-1))/24
    have h₂ : F.a*F.b*G.d-G.b*F.c*F.d = 0 := by
      linear_combination (hv 1-hv (-1))/4-h₁
    apply Form.not_both h₀ hm
    · apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hp)
      linear_combination G.a*h₂-G.b*h₁
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hp)
    linear_combination G.c*h₂-G.d*h₁
  have hn : (∏ i ∈ S, -x i) = ∏ i ∈ S, x i := by
    have hm (i : ι) : -x i = (-1:ℂ)*x i := (neg_one_mul _).symm
    simp only [hm, prod_mul_distrib, prod_const, hc]
    norm_num
  simpa [P, hn] using he 0

end Directions.BandGap.Lift.Fu
