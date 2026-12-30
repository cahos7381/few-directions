/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSevenSum
public import Lift30.Torsion.FuMultiplicity

/-!
# A common root sum in the two adjacent quartics
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

open Polynomial

variable {G : Form} {m : ℕ} {z s t : ℂ}

theorem third_term (h : A.card = 4) :
    (∏ x ∈ A, (2-x)) - (∏ x ∈ A, (-2-x)) -
    2*(∏ x ∈ A, (1-x)) + 2*(∏ x ∈ A, (-1-x)) = -12 * ∑ x ∈ A, x := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he,hf,rfl⟩ := card_eq_four.mp h
  simp [ha,hb,hc,hd,he,hf]
  ring

theorem opposite_sum (hn : head F G s t ≠ 0) (ha : A.card = 4) (hb : B.card = 4)
    (hu : ∀ x ∈ A, (quartic F (G.scale s t)).eval x = 0)
    (hv : ∀ x ∈ B, (quartic F (G.scale (-s) t)).eval x = 0) :
    (∑ x ∈ A, x) = ∑ x ∈ B, x := by
  have hh (u : ℂ) :
      head F G s t * ((∏ x ∈ A, (u-x)) - ∏ x ∈ B, (u-x)) =
      2*((F.a*u+F.b)^2*G.d - G.b*t*(F.c*u+F.d)^2) := by
    have hx := fourth_product _ Function.injective_id.injOn ha (quartic_degree ..) hu u
    have hy := fourth_product _ Function.injective_id.injOn hb (quartic_degree ..) hv u
    rw [quartic_head] at hx hy
    simp only [quartic, eval_sub, eval_mul, eval_add, eval_X, eval_pow, eval_C,
      id_eq, head, Form.scale] at hx hy
    unfold head
    linear_combination -hx - hy
  apply mul_left_cancel₀ hn
  linear_combination (head F G s t*(third_term ha - third_term hb) -
    hh 2 + hh (-2) + 2*hh 1 - 2*hh (-1))/12

theorem seven_opposite (hm : Odd m) (hz : z^m = -s) (hs : Sign s)
    (ha : A.card = 4) (hb : B.card = 3) (hu : ∀ x ∈ A, x^m = -s)
    (hv : ∀ x ∈ B, x^m = s) (he : z + (∑ x ∈ B, x) = ∑ x ∈ A, x) :
    z ∈ A ∨ -z ∈ B := by
  have hn : z ≠ 0 := by
    intro e
    have hp : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
    exact hs.ne (neg_eq_zero.mp (hz.symm.trans (by rw [e,zero_pow hp.ne'])))
  have hu' (x) (hx : x ∈ A) : (x/z)^m = 1 := by
    rw [div_pow,hu _ hx,hz,div_self (neg_ne_zero.mpr hs.ne)]
  have hv' (x) (hx : x ∈ B) : ((-x)/z)^m = 1 := by
    rw [div_pow,hm.neg_pow,hv _ hx,hz,div_self (neg_ne_zero.mpr hs.ne)]
  have he' : (∑ x ∈ A, x/z) + (∑ x ∈ B, (-x)/z) = 1 := by
    rw [← sum_div,← sum_div,sum_neg_distrib,← add_div,← he,add_neg_cancel_right,div_self hn]
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp ha
  obtain ⟨e,f,g,h₇,h₈,h₉,rfl⟩ := card_eq_three.mp hb
  have h : a/z+b/z+c/z+d/z+(-e/z + -f/z + -g/z) = 1 := by
    simpa [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,add_assoc] using he'
  have ht := seven_odd hm (hu' a (by simp)) (hu' b (by simp)) (hu' c (by simp))
    (hu' d (by simp)) (hv' e (by simp)) (hv' f (by simp)) (hv' g (by simp)) h
  simp only [div_eq_one_iff_eq hn] at ht
  simp only [mem_insert,mem_singleton]
  rcases ht with h|h|h|h|h|h|h <;> rw [← h] <;> simp

end Directions.BandGap.Lift.Fu
