module

public import Addenda.Asymptotics.Anti28Cross

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Plane
open Polynomial
variable {ι : Type*} [Fintype ι] {p : ι → V} {S : Finset ι} {T L : ι → V → ℝ}
variable {r d : ℕ} {A : Ring3} {x e : V} {i j : ι} {a : ℝ} {B : Polynomial ℝ}

omit [Fintype ι] in
theorem pair_chord (ht : Rows p r T) (hx : x=a • p i) (he : x+e=p j) (t : ℝ) :
    T i (x+t • e) = t^r * T i (p j) ∧
    T j (x+t • e) = ((1-t)*a)^r * T j (p i) := by
  have h₁ : x+t • e = t • p j + ((1-t)*a) • p i := by
    rw [← he,← smul_smul,← hx,smul_add,add_comm _ ((1-t) • x),
      ← add_assoc,← add_smul,sub_add_cancel,one_smul]
  constructor
  · rw [h₁,ht.shift,(ht.form i).homogeneous]
  rw [h₁,add_comm,ht.shift,(ht.form j).homogeneous]

omit [Fintype ι] in
theorem chord_scalar (ht : Rows p r T) (hx : x=a • p i) (he : x+e=p j) (t : ℝ) :
    a^r * (-(-1:ℝ)^r * T i (x+t • e)) * (1-t)^r -
      (-(-1:ℝ)^r * T j (x+t • e)) * (-t)^r =
      (2 * -(-1:ℝ)^r * a^r * T i (p j)) * (t^r * (1-t)^r) := by
  obtain ⟨h₁,h₂⟩ := pair_chord ht hx he t
  have h₃ : -(-1:ℝ)^r * T j (x+t • e) = (1-t)^r * a^r * T i (p j) := by
    rw [h₂,ht.swap i j,mul_pow]
    ring
  rw [h₁,h₃,show -t=(-1:ℝ)*t by ring,mul_pow]
  ring

theorem Dense.chord_divisor (hd : Dense p S A d (3*r-1))
    (hu : d≤r+1) (hr : 1≤r) (ht : Rows p r T)
    (hi : i∈S) (hj : j∈S) (hne : T i (p j) ≠ 0)
    (hx : x=a • p i) (he : x+e=p j) (ha : a≠0) (hv : MvPolynomial.eval e A≠0)
    (hb : ∀ t, B.eval t = MvPolynomial.eval (x+t • e) A) :
    B ∣ X^r * (1-X)^r := by
  obtain ⟨L,hL⟩ := ht.table
  obtain ⟨P,Q,hR⟩ := reduce_table hL hd hr hv
  have hw : MvPolynomial.eval x A = 0 := by
    rw [hx,hd.form.eval_smul,hd.vanish _ hi,mul_zero]
  have hz : MvPolynomial.eval (x+e) A = 0 := by rw [he,hd.vanish _ hj]
  have hc := hR.cross hd hu hb hw hz
  have h₁ := Multiple.of_line
    (F:=fun Y => pair L T Y (p i) - -(-1:ℝ)^r * T i Y)
    hb (hL.column_mod hd (by omega) i)
  have h₂ := Multiple.of_line
    (F:=fun Y => pair L T Y (p j) - -(-1:ℝ)^r * T j Y)
    hb (hL.column_mod hd (by omega) j)
  let k := 2 * -(-1:ℝ)^r * a^r * T i (p j)
  have hk : k ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)))) (pow_ne_zero _ ha)) hne
  have hdiv : Multiple B (fun t => k * (t^r * (1-t)^r)) := by
    apply ((hc.sub (h₁.mul (C (a^r)*(1-X)^r))).add (h₂.mul ((-X)^r))).congr
    intro t
    simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X,eval_neg]
    rw [show pair L T (x+t • e) x = a^r * pair L T (x+t • e) (p i) by
      exact (congrArg (pair L T (x+t • e)) hx).trans
        ((pair.second ht.form _).homogeneous a (p i))]
    rw [he]
    unfold k
    rw [← chord_scalar ht hx he]
    ring
  refine (hdiv.mul (C k⁻¹)).dvd ?_
  intro t
  simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X]
  rw [mul_right_comm,mul_inv_cancel₀ hk,one_mul]

end Plane
end Directions.Anti

