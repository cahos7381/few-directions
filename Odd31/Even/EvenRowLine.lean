/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenAxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

variable {i j m n r : ℕ}

theorem row_height (hx : x ∈ rowModel r m n) : x.im=0 ∨ x.im=1 ∨ x.im= -1 := by
  by_cases hn : x.im=0
  · exact Or.inl hn
  exact Or.inr (abs_eq (by norm_num : (0:ℝ)≤1) |>.mp (outside hx hn).1)

theorem row_corner (hx : x ∈ rowModel r m n) (hp : x.im=0) (hn : x≠0) :
    0 < m+n := by
  have hx' : x=x.re • (1:ℂ) := by apply Complex.ext <;> simp [hp]
  have he : x.re ≠ 0 := fun hh => hn (by rw [hx',hh,zero_smul])
  have ha : |x.re| ∈ halves m n := ((axis_of_rows _ _ _).test _ he).mp (by rw [←hx'];exact hx)
  rw [←halves_card]
  exact card_pos.mpr ⟨_,ha⟩

theorem Match.row_step (h : Match (rowModel r m n) (rowModel r m n) F) (hi : i<r) :
    let a := (i:ℝ)*(F 1).im + (F I).im
    a=0 ∨ a=1 ∨ a= -1 := by
  have hh := row_height (h.mem (rows_member m n hi))
  rw [h.coord] at hh
  simpa [spoke] using hh

theorem Match.row_horizontal (h : Match (rowModel r m n) (rowModel r m n) F)
    (hb : 3≤r ∨ 2≤m+n) (hex : ¬(r=3 ∧ m=1 ∧ n=0)) : (F 1).im=0 := by
  by_cases hm : 2≤m+n
  · exact h.horizontal hm
  have hr := hb.resolve_right hm
  have h₀ := h.row_step (show 0<r by omega)
  have h₁ := h.row_step (show 1<r by omega)
  have h₂ := h.row_step (show 2<r by omega)
  norm_num at h₀ h₁ h₂
  by_contra hn
  have hd : ((F 1).im=1 ∧ (F I).im= -1) ∨ ((F 1).im= -1 ∧ (F I).im=1) := by
    grind only
  have h₃ : r=3 := by
    by_contra! hh
    have hu := h.row_step (show 3<r by omega)
    norm_num at hu
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hu with hu|hu|hu <;> linarith
  have hh : (F (spoke (1:ℕ))).im=0 := by
    rw [h.coord]
    simp [spoke]
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩ <;> linarith
  have hp := row_corner (h.mem (rows_member m n (show 1<r by omega))) hh (h.ne (spoke_ne _))
  have hn' : n=1 := by omega
  have hx : (1/2:ℝ) ∈ halves m n :=
    mem_union_right _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
  have hv := row_height (h.mem (arm_mem (row r) hx))
  rw [h.smul,smul_im,smul_eq_mul] at hv
  rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hv with hv|hv|hv <;> linarith

theorem Match.row_slope (h : Match (rowModel r m n) (rowModel r m n) F)
    (hr : 2≤r) (hh : (F 1).im=0) :
    F 1=1 ∨ F 1= -1 := by
  let t := (F 1).re
  have h₁ : F 1 = t • (1:ℂ) := by apply Complex.ext <;> simp [t,hh]
  have hp := h.stretch hr h₁
  have hn : t ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hp)
  have h₂ : F.symm 1 = t⁻¹ • (1:ℂ) := by
    rw [F.symm_apply_eq,h.smul,h₁,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have hq := h.symm.stretch hr h₂
  rw [abs_inv,one_le_inv₀ (abs_pos.mpr hn)] at hq
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp (hq.antisymm hp) with he|he
  · left
    rw [h₁,he,one_smul]
  right
  rw [h₁,he,neg_one_smul]

end FamilyKey

end Directions.Critical
