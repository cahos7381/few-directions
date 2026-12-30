module

public import Addenda.Asymptotics.Anti28ChordDivisor
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open Polynomial

variable {r d : ℕ} {A : Ring3} {F : V → ℝ} {x e : V} {B : Polynomial ℝ}

theorem Fiber.derivative (hf : Form d F)
    (he : ∀ t, B.eval t = F (x+t • e)) (t : ℝ) :
    B.derivative.eval t = fderiv ℝ F (x+t • e) e := by
  have hh := B.hasDerivAt t
  simp_rw [he] at hh
  exact hh.unique (hf.along e x t)

theorem Form.polar (hf : Form d F) (e : V) :
    Form (d-1) (fun x => fderiv ℝ F x e) := by
  obtain ⟨P,hP,hv,_⟩ := Fiber.line hf e
  have he (x : V) : fderiv ℝ F x e = (P x).coeff 1 := by
    have hh := Fiber.derivative hf (hv x) 0
    simpa only [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_zero,
      zero_smul,add_zero,zero_add,mul_one] using hh.symm
  simp_rw [he]
  exact hP.coeff 1

theorem Form.self_zero (hf : Form d F) (hz : F x = 0) :
    fderiv ℝ F x x = 0 := by
  have he : ∀ a : ℝ, F (x+a • x) = 0 := by
    intro a
    rw [show x+a • x=(1+a) • x by rw [add_smul,one_smul],hf.homogeneous,hz,mul_zero]
  have hd := hf.along x x 0
  simp only [he,zero_smul,add_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem Form.choose_scale (hf : Form d F) {y : V} (hz : F x = 0)
    (hn : fderiv ℝ F x y ≠ 0) : ∃ a : ℝ, a ≠ 0 ∧ F (x-a • y) ≠ 0 := by
  by_contra! hh
  have h (t : ℝ) : F (x+t • y) = 0 := by
    by_cases ht : t=0
    · simpa [ht] using hz
    simpa using hh (-t) (neg_ne_zero.mpr ht)
  have hd := hf.along y x 0
  simp only [h,zero_smul,add_zero] at hd
  exact hn (hd.unique (hasDerivAt_const _ _))

theorem simple_degree (hd : B ∣ X^r * (1-X)^r)
    (h₀ : B.derivative.eval 0 ≠ 0) (h₁ : B.derivative.eval 1 ≠ 0) :
    B.natDegree ≤ 2 := by
  have hs : Splits (1-X : Polynomial ℝ) := by
    simpa using (Splits.X_sub_C (1:ℝ)).neg
  have hn : (1-X : Polynomial ℝ) ≠ 0 := by
    simpa using neg_ne_zero.mpr (X_sub_C_ne_zero (1:ℝ))
  have hh := ((Splits.X.pow r).mul (hs.pow r)).of_dvd
    (mul_ne_zero (pow_ne_zero r X_ne_zero) (pow_ne_zero r hn)) hd
  have hmul (x : ℝ) (hx : B.derivative.eval x ≠ 0) : B.rootMultiplicity x ≤ 1 := by
    have h := rootMultiplicity_sub_one_le_derivative_rootMultiplicity B x
    rw [rootMultiplicity_eq_zero (show ¬B.derivative.IsRoot x from hx)] at h
    omega
  have hr : B.roots ≤ ({0,1} : Multiset ℝ) := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [count_roots]
    by_cases hx : x=0
    · subst x
      simpa using hmul _ h₀
    by_cases hy : x=1
    · subst x
      simpa using hmul _ h₁
    have he : ¬ B.IsRoot x := by
      intro h
      have hh' := h.dvd hd
      rw [Polynomial.IsRoot,eval_mul,eval_pow,eval_pow,eval_X,eval_sub,eval_one,eval_X] at hh'
      exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hy))) hh'
    rw [rootMultiplicity_eq_zero he]
    exact Nat.zero_le _
  rw [hh.natDegree_eq_card_roots]
  simpa using Multiset.card_le_card hr

namespace Plane

variable {ι : Type*} [Fintype ι] {p : ι → V} {S : Finset ι} {T : ι → V → ℝ} {i j : ι}

def value (A : Ring3) (x : V) := MvPolynomial.eval x A

theorem Dense.chord_degree (hd : Dense p S A d (3*r-1))
    (hu : d≤r+1) (hr : 1≤r) (ht : Rows p r T)
    (hi : i∈S) (hj : j∈S) (hne : T i (p j) ≠ 0)
    (hij : fderiv ℝ (value A) (p i) (p j) ≠ 0)
    (hji : fderiv ℝ (value A) (p j) (p i) ≠ 0) : d≤2 := by
  have hf : Form d (value A) := Form.of_rep hd.form
  obtain ⟨a,ha,he⟩ := hf.choose_scale (hd.vanish j hj) hji
  let x := a • p i
  let e := p j - x
  have hs : x+e=p j := by simp [e]
  obtain ⟨P,hP,hv,hc⟩ := Fiber.line hf e
  have hw : (P x).natDegree=d := natDegree_eq_of_le_of_coeff_ne_zero (hP.deg x)
    (by rw [hc]; exact he)
  have hdiv := hd.chord_divisor hu hr ht hi hj hne (show x=a • p i from rfl) hs
    ha he (hv x)
  have h₁ := hf.self_zero (x:=p i) (hd.vanish i hi)
  have h₂ := hf.self_zero (x:=p j) (hd.vanish j hj)
  rw [← hw]
  apply simple_degree hdiv
  · rw [Fiber.derivative hf (hv x),zero_smul,add_zero]
    have he' : fderiv ℝ (value A) (p i) e ≠ 0 := by
      simp only [e,x,map_sub,map_smul,h₁,smul_zero,sub_zero]
      exact hij
    exact (show fderiv ℝ (value A) x e = a^(d-1) * fderiv ℝ (value A) (p i) e from
      (hf.polar e).homogeneous a (p i)).symm ▸ mul_ne_zero (pow_ne_zero _ ha) he'
  rw [Fiber.derivative hf (hv x),one_smul,hs]
  simp only [e,x,map_sub,map_smul,h₂,zero_sub,smul_eq_mul]
  exact neg_ne_zero.mpr (mul_ne_zero ha hji)

end Plane
end Directions.Anti

