/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuRigidity

/-!
# The two algebraic phases for the maximal graphs
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

theorem cyclo_sixty (hw : IsPrimitiveRoot w 60) :
    w^16+w^14-w^10-w^8-w^6+w^2+1 = 0 := by
  have ht (n : ℕ) (hn : 0 < 2*n) (hl : 2*n < 60) : w^n + 1 ≠ 0 := by
    intro e
    apply hw.pow_ne_one_of_pos_of_lt hn.ne' hl
    rw [mul_comm,pow_mul,eq_neg_of_add_eq_zero_left e]
    norm_num
  have h : w^20 - w^10 + 1 = 0 := by
    apply mul_left_cancel₀ (ht 10 (by decide) (by decide))
    linear_combination phase_half hw
  have hn : w^4 - w^2 + 1 ≠ 0 := by
    intro e
    apply ht 6 (by decide) (by decide)
    linear_combination (w^2+1)*e
  apply mul_left_cancel₀ hn
  linear_combination h

def primary (w : ℂ) := w^12-w^18
def shifted (w : ℂ) := w^11-w^19

def radius (w : ℂ) (i : Fin 5) :=
  if i = 0 then primary w else shifted (w^phase i)

structure RealPole (p : ℂ) : Prop where
  real : conj p = p
  nz : p ≠ 0
  off : ‖p‖ ≠ 1

theorem phase_conj (hw : IsPrimitiveRoot w 60) {a b : ℕ} (he : a+b = 30) :
    conj (w^a) = -w^b := by
  have hu : ‖w^a‖ = 1 := by rw [norm_pow,hw.norm'_eq_one (by decide),one_pow]
  apply mul_left_cancel₀ (unit_ne hu)
  rw [unit_conj hu,mul_neg,← pow_add,he,phase_half hw,neg_neg]

theorem phase_square (hw : IsPrimitiveRoot w 60) {a b d : ℕ} (he : a+b = 30) (hd : a+d = b) :
    (w^a-w^b)^2 = 2-w^d-(w^d)⁻¹ := by
  have h₁ : w^a*w^b = -1 := by rw [← pow_add,he,phase_half hw]
  have h₂ : w^b = w^a*w^d := by rw [← pow_add,hd]
  have hn := pow_ne_zero d (hw.ne_zero (by decide))
  apply mul_right_cancel₀ hn
  calc
    (w^a-w^b)^2*w^d = w^a*w^b*(1-w^d)^2 := by rw [h₂]; ring
    _ = (2-w^d-(w^d)⁻¹)*w^d := by
      rw [h₁,sub_mul,inv_mul_cancel₀ hn]
      ring

theorem phase_real (hw : IsPrimitiveRoot w 60) {a b d : ℕ} (he : a+b = 30) (hd : a+d = b)
    (hlo : 0 < 6*d) (hhi : 6*d < 60) : RealPole (w^a-w^b) := by
  have hr : conj (w^a-w^b) = w^a-w^b := by
    rw [map_sub,phase_conj hw he,phase_conj hw (show b+a=30 by omega)]
    ring
  have hx := hw.ne_zero (by decide)
  refine ⟨hr,sub_ne_zero.mpr (fun h => by have := hw.pow_inj (by omega) (by omega) h; omega),?_⟩
  intro ho
  have ht := unit_conj ho
  rw [hr, ← sq, phase_square hw he hd] at ht
  have hq : (w^d)^2-w^d+1 = 0 := by
    linear_combination -w^d*ht - inv_mul_cancel₀ (pow_ne_zero d hx)
  apply hw.pow_ne_one_of_pos_of_lt hlo.ne' hhi
  rw [mul_comm,pow_mul]
  linear_combination ((w^d)^3-1)*(w^d+1)*hq

theorem primary_real (hw : IsPrimitiveRoot w 60) : RealPole (primary w) :=
  phase_real hw (d := 6) (by decide) (by decide) (by decide) (by decide)

theorem shifted_real (hw : IsPrimitiveRoot w 60) : RealPole (shifted w) :=
  phase_real hw (d := 8) (by decide) (by decide) (by decide) (by decide)

theorem radius_real (hw : IsPrimitiveRoot w 60) (i : Fin 5) : RealPole (radius w i) := by
  unfold radius
  split
  · exact primary_real hw
  exact shifted_real (hw.pow_of_coprime _ (phase_coprime i))

theorem shifted_square (hw : IsPrimitiveRoot w 60) :
    (shifted w)^2 = 2-w^8-(w^8)⁻¹ :=
  phase_square hw (by decide) (by decide)

end Directions.BandGap.Lift.Fu
