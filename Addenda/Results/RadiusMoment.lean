module

public import Addenda.Configurations.Step

/-!
# A ten-term relation for a translated vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

def Aligned (j : ℚ) (x z w : ℂ) :=
  (x+1+z)*(w+j) = (conj x+1+conj z)*(conj w+j)

def Collected (j : ℚ) (x z w a b c : ℂ) :=
  ∀ t, Conductor.weight t a (j*x) + Conductor.weight t b (j*z) + Conductor.weight t c w +
      Conductor.weight t (c*a) (w*x) + Conductor.weight t (c*b) (w*z) = 0

theorem five {d e f g : ℂ} (hm : ∀ t : ℕ, t < 10 →
    pair a x t + pair b y t + pair c z t + pair d f t + pair e g t = 0) :
    ∀ s : ℂ, Conductor.weight s a x + Conductor.weight s b y + Conductor.weight s c z +
      Conductor.weight s d f + Conductor.weight s e g = 0 := by
  let A : Fin 10 → ℂ := ![a,conj a,b,conj b,c,conj c,d,conj d,e,conj e]
  let B : Fin 10 → ℂ := ![x,-conj x,y,-conj y,z,-conj z,f,-conj f,g,-conj g]
  intro s
  have H := collect univ A B s (by
    intro t ht
    have h := hm t (by simpa using ht)
    unfold pair at h
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change x*a^t + (-conj x*(conj a)^t + (y*b^t + (-conj y*(conj b)^t +
      (z*c^t + (-conj z*(conj c)^t + (f*d^t + (-conj f*(conj d)^t +
      (g*e^t + -conj g*(conj e)^t)))))))) = 0
    linear_combination h)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at H
  change (if a = s then x else 0) + ((if conj a = s then -conj x else 0) +
    ((if b = s then y else 0) + ((if conj b = s then -conj y else 0) +
    ((if c = s then z else 0) + ((if conj c = s then -conj z else 0) +
    ((if d = s then f else 0) + ((if conj d = s then -conj f else 0) +
    ((if e = s then g else 0) + (if conj e = s then -conj g else 0))))))))) = 0 at H
  have neg (b : Prop) [Decidable b] (c : ℂ) :
      (if b then -c else 0) = -(if b then c else 0) := by split <;> simp
  simp only [neg] at H
  unfold Conductor.weight
  linear_combination H

theorem Aligned.raise {e : ℕ} (H : Aligned j x z w)
    (hh : 0 < h) (he : e.Coprime h)
    (hx : x^h = 1) (hz : z^h = 1) (hw : w^h = 1) :
    Aligned j (x^e) (z^e) (w^e) := by
  obtain ⟨f,hf,hpow⟩ := transport hh he (one_ne_zero : (1:ℂ) ≠ 0)
  have fp {u : ℂ} (hu : u^h = 1) : f u = u^e := by
    simpa only [hf,mul_one] using hpow u ((mem_roots hh).mpr hu) 1
  have hf' {u : ℂ} (hu : u^h = 1) (c : ℂ) := hpow u ((mem_roots hh).mpr hu) c
  have g := congrArg f H
  simp only [add_mul,map_add,one_mul,hf' hx,hf' hz,hf' (conjugate hx),
    hf' (conjugate hz),fp hw,fp (conjugate hw)] at g
  have hj : f j = j := by
    simpa [Algebra.smul_def,hf] using
      map_rat_smul f j (1:ℂ)
  rw [hj] at g
  unfold Aligned
  rw [map_pow,map_pow,map_pow]
  linear_combination g

theorem Aligned.frequencies {e : ℕ} (H : Aligned j x z w)
    (hh : 0 < h) (he : ∀ t : ℕ, t < 10 → (e*t+1).Coprime h)
    (hx : x^h = 1) (hz : z^h = 1) (hw : w^h = 1) :
    Collected j x z w (x^e) (z^e) (w^e) := by
  apply five
  intro t ht
  have g := H.raise hh (he t ht) hx hz hw
  unfold Aligned at g
  simp only [pow_succ,pow_mul,map_mul] at g
  unfold pair
  simp only [map_mul,map_ratCast,mul_pow,map_pow] at g ⊢
  linear_combination g

end Radius

end Directions
