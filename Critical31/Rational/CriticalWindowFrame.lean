/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Singleton.SingleWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Oriented coordinates based at two successive vectors. -/

namespace IndexedSpokes

open Complex
variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {i j k m : ℕ} {x y z u v : ℂ} {a b r : ℝ}

def frame (x y z : ℂ) : ℂ := ⟨det z y / det x y, det x z / det x y⟩

theorem frame_first (h : det x y ≠ 0) : frame x y x = 1 := by
  apply Complex.ext <;> simp [frame,h]

theorem frame_second (h : det x y ≠ 0) : frame x y y = I := by
  apply Complex.ext <;> simp [frame,h]

theorem frame_add (x y u v : ℂ) : frame x y (u+v) = frame x y u + frame x y v := by
  apply Complex.ext <;> simp [frame,det_add_left,det_add_right,add_div]

theorem frame_sub (x y u v : ℂ) : frame x y (u-v) = frame x y u - frame x y v := by
  apply Complex.ext <;> simp [frame,det_sub_left,det_sub_right,sub_div]

theorem frame_smul (x y u : ℂ) (a : ℝ) : frame x y (a • u) = a • frame x y u := by
  apply Complex.ext <;> simp only [frame,det_smul_left,det_smul_right,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,mul_div_assoc]

theorem frame_inj (h : det x y ≠ 0) : Function.Injective (frame x y) := by
  intro u v he
  have hf (z : ℂ) : z = (frame x y z).re • x + (frame x y z).im • y :=
    decompose x y z h
  exact (hf u).trans (by rw [he];exact (hf v).symm)

theorem frame_det (h : det x y ≠ 0) (u v : ℂ) :
    det (frame x y u) (frame x y v) = det u v / det x y := by
  change (det u y / det x y) * (det x v / det x y) -
    (det x u / det x y) * (det v y / det x y) = _
  field_simp
  unfold det
  ring

theorem frame_turn (h : det x y ≠ 0) (u v z : ℂ) :
    Directions.turn (frame x y u) (frame x y v) (frame x y z) = Directions.turn u v z / det x y := by
  rw [Directions.turn,Directions.turn,←frame_sub,←frame_sub,frame_det h]

def window (C : IndexedSpokes) (l : ℤ) (i : ℕ) : ℂ :=
  frame (C.p l) (C.p (l+1)) (C.p (l+i))

theorem window_first (C : IndexedSpokes) (l : ℤ) : C.window l 0 = 1 := by
  rw [window,Nat.cast_zero,add_zero,frame_first (C.adj_pos _).ne']

theorem window_second (C : IndexedSpokes) (l : ℤ) : C.window l 1 = I := by
  rw [window,Nat.cast_one,frame_second (C.adj_pos _).ne']

theorem window_rec (C : IndexedSpokes) (l : ℤ) (i : ℕ) (a r : ℝ) :
    C.Rec (l+i) a r ↔ C.window l (i+2) = a • C.window l (i+1) - r • C.window l i := by
  simp only [Rec,window,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,←add_assoc,←frame_smul,←frame_sub]
  exact (frame_inj (C.adj_pos l).ne').eq_iff.symm

namespace SingleContext

variable (H : C.SingleContext)
include H

theorem window_order (l : ℤ) (i j : ℕ) (hi : i<j) (hj : j<9) :
    0 < det (C.window l i) (C.window l j) := by
  have hs := H.count
  rw [window,window,frame_det (C.adj_pos _).ne']
  exact div_pos (C.order _ _ (by omega) (by omega)) (C.adj_pos _)

theorem window_height (l : ℤ) (j : ℕ) (hi : 0<j) (hj : j<9) : 0 < (C.window l j).im := by
  have hs := H.count
  exact div_pos (C.order l (l+j) (by omega) (by omega)) (C.adj_pos _)

theorem window_no_four (l : ℤ) (i : ℕ) :
    ¬(Directions.turn (C.window l i) (C.window l (i+1)) (C.window l (i+2)) = 0 ∧
      Directions.turn (C.window l (i+1)) (C.window l (i+2)) (C.window l (i+3)) = 0) := by
  have hp := (C.adj_pos l).ne'
  simpa only [window,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,←add_assoc,frame_turn hp,
    div_eq_zero_iff,hp,or_false] using H.no_four (l+i)

end SingleContext

end IndexedSpokes

end Directions.Critical
