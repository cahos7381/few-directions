/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexPolygon
public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! General position on the quadratic level set of a constant recurrence. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def ellipse (a : ℝ) (u v z : ℂ) :=
  (det u z)^2 - a * det u z * det v z + (det v z)^2

theorem ellipse_pos (ha : 0 < a) (hb : a < 2) (huv : det u v ≠ 0) (hz : z ≠ 0) :
    0 < ellipse a u v z := by
  have hs : 0 < (det u z)^2 + (det v z)^2 := by
    by_contra! he
    have h₁ : det u z = 0 := by nlinarith [sq_nonneg (det v z)]
    have h₂ : det v z = 0 := by nlinarith [sq_nonneg (det u z)]
    have h := decompose u v z huv
    rw [det_swap v z,h₁,h₂,neg_zero,zero_div,zero_smul,zero_smul,zero_add] at h
    exact hz h
  unfold ellipse
  linarith [mul_pos (sub_pos.mpr hb) hs,mul_nonneg ha.le (sq_nonneg (det u z - det v z))]

theorem ellipse_chord (a t : ℝ) (u v p q : ℂ) :
    ellipse a u v (p + t • (q-p)) = (1-t)*ellipse a u v p + t*ellipse a u v q -
      t*(1-t)*ellipse a u v (q-p) := by
  simp only [ellipse,det_add_right,det_smul_right,det_sub_right]
  ring

theorem ellipse_general (ha : 0 < a) (hb : a < 2) (huv : det u v ≠ 0)
    (he : ∀ z ∈ P, ellipse a u v z = b) : General P := by
  intro x hx y hy z hz hxy hxz hyz hcol
  rw [collinear_iff_code hxy hxz,code_eq_iff (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hxz.symm)] at hcol
  obtain ⟨t,ht⟩ := hcol
  have ht₀ : t ≠ 0 := by
    intro hh
    rw [hh,zero_smul] at ht
    exact hxy (sub_eq_zero.mp ht.symm).symm
  have ht₁ : 1-t ≠ 0 := by
    intro hh
    rw [←sub_eq_zero.mp hh,one_smul] at ht
    exact hyz (sub_left_inj.mp ht).symm
  have hs := ellipse_chord a t u v x z
  rw [ht,add_sub_cancel,he _ hy,he _ hx,he _ hz] at hs
  have hp := ellipse_pos ha hb huv (sub_ne_zero.mpr hxz.symm)
  exact mul_ne_zero (mul_ne_zero ht₀ ht₁) hp.ne' (by linarith)

namespace IndexedSpokes

variable (C : IndexedSpokes)

theorem constant_small (h : ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i) : a < 2 := by
  by_contra! hn
  have growth (n : ℕ) :
      0 ≤ det (C.p 0) (C.p n) ∧ det (C.p 0) (C.p n) < det (C.p 0) (C.p (n+1)) := by
    induction n with
    | zero =>
      have hs := C.two
      simpa using (C.order 0 1 (by decide) (by omega))
    | succ n ih =>
      rw [Nat.cast_succ,show (n:ℤ)+1+1=n+2 by omega,h n,det_sub_right,det_smul_right]
      have ht := ih.1.trans_lt ih.2
      exact ⟨ht.le,by nlinarith [mul_le_mul_of_nonneg_right hn ht.le,ih.2]⟩
  have hs := C.two
  obtain ⟨h₁,h₂⟩ := growth (C.s-1)
  have he := h₁.trans_lt h₂
  rw [show ((C.s-1:ℕ):ℤ)+1 = 0+C.s by omega,C.turn,det_neg_right,det_self,neg_zero] at he
  exact he.false

theorem constant_inv (h : ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i) (n : ℕ) :
    det (C.p 1) (C.p (n+1)) = det (C.p 0) (C.p n) ∧
    det (C.p 0) (C.p (n+1)) = a * det (C.p 0) (C.p n) - det (C.p 1) (C.p n) ∧
    ellipse a (C.p 0) (C.p 1) (C.p n) = (det (C.p 0) (C.p 1))^2 := by
  induction n with
  | zero => simp [ellipse,det_swap (C.p 0) (C.p 1)]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    rw [Nat.cast_succ,show (n:ℤ)+1+1=n+2 by omega,h n,det_sub_right,det_sub_right,
      det_smul_right,det_smul_right,h₁]
    refine ⟨h₂.symm,rfl,?_⟩
    unfold ellipse at h₃ ⊢
    rw [h₁,h₂,←h₃]
    ring

theorem constant_ellipse (h : ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i) (l : ℤ) :
    ellipse a (C.p 0) (C.p 1) (C.p l) = (det (C.p 0) (C.p 1))^2 := by
  have hp : Function.Periodic (fun k : ℤ => ellipse a (C.p 0) (C.p 1) (C.p k)) C.s := by
    intro k
    simp only [C.turn,ellipse,det_neg_right]
    ring
  have hs : (0:ℤ) < C.s := by have := C.two;omega
  have he := (C.constant_inv h (l%C.s).toNat).2.2
  rw [Int.toNat_of_nonneg (Int.emod_nonneg l hs.ne'),Int.emod_def,mul_comm (C.s:ℤ)] at he
  have hh := (hp.int_mul (l/C.s)).sub_eq l
  simp only [Int.cast_id] at hh
  exact hh.symm.trans he

end IndexedSpokes

end Directions.Critical
