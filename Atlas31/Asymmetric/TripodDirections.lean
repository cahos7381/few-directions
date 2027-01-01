/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.TripodLabels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Tripod

open Complex

variable {q t a b : ℝ} {x y z : ℂ}

theorem Valid.simple (h : Valid q t) (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y) :
    code (x + t • y) ∈ labels q := by
  obtain ⟨z,hz,_,hyz,he⟩ := third hx hy hne
  have h₀ : x+y = -z := eq_neg_of_add_eq_zero_left he
  have hh : q • (x + t • y) = y-q • z := by
    rw [smul_add,smul_smul,mul_comm,h.law,add_smul,one_smul,←add_assoc,←smul_add,h₀,smul_neg]
    abel
  rw [←code_smul _ h.qnz,hh]
  exact include_edges hy hz hyz (by simp [edges])

theorem Valid.large (h : Valid q t) (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y) :
    code (x + (t*q) • y) ∈ labels q := by
  obtain ⟨z,hz,_,hyz,he⟩ := third hx hy hne
  have h₀ : x+y = -z := eq_neg_of_add_eq_zero_left he
  have hh : x + (t*q) • y = q • y-z := by
    rw [h.law,add_smul,one_smul,add_comm (q • y),←add_assoc,h₀]
    abel
  rw [hh]
  exact include_edges hy hz hyz (by simp [edges])

def Pair (q a : ℝ) : Prop := a=1 ∨ a=q

theorem split_coeff (h : a ∈ coeffs q t) : Pair q a ∨ ∃ u, Pair q u ∧ a=-(t*u) := by
  rcases mem_coeffs.mp h with rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨1,Or.inl rfl,by rw [mul_one]⟩
  exact Or.inr ⟨q,Or.inr rfl,rfl⟩

theorem Valid.diff (h : Valid q t) (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y)
    (ha : Pair q a) (hb : Pair q b) : code (a • x-b • y) ∈ labels q := by
  apply include_edges hx hy hne
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simp [edges]
  · simp [edges]
  · simp [edges]
  rw [←smul_sub,code_smul _ h.qnz]
  simp [edges]

theorem Valid.mix (h : Valid q t) (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y)
    (ha : Pair q a) (hb : Pair q b) : code (a • x-(-(t*b)) • y) ∈ labels q := by
  rw [neg_smul,sub_neg_eq_add]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rw [one_smul,mul_one]
    exact h.simple hx hy hne
  · rw [one_smul]
    exact h.large hx hy hne
  · rw [mul_one]
    exact h.special hx hy hne
  rw [mul_comm,mul_smul,←smul_add,code_smul _ h.qnz]
  exact h.simple hx hy hne

theorem Valid.cross (h : Valid q t) (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y)
    (ha₀ : a ∈ coeffs q t) (hb₀ : b ∈ coeffs q t) : code (a • x-b • y) ∈ labels q := by
  rcases split_coeff ha₀ with ha|⟨a,ha,rfl⟩ <;> rcases split_coeff hb₀ with hb|⟨b,hb,rfl⟩
  · exact h.diff hx hy hne ha hb
  · exact h.mix hx hy hne ha hb
  · rw [code_sub_swap]
    exact h.mix hy hx hne.symm hb ha
  rw [←neg_mul,←neg_mul,mul_smul,mul_smul,←smul_sub,code_smul _ (neg_ne_zero.mpr h.tnz)]
  exact h.diff hx hy hne ha hb

theorem Valid.cover (h : Valid q t) : codes (shape q t) ⊆ labels q := by
  intro d hd
  obtain ⟨x,hx₀,y,hy₀,hn,rfl⟩ := mem_codes.mp hd
  rcases mem_shape.mp hx₀ with rfl|⟨x,hx,a,ha,rfl⟩ <;>
    rcases mem_shape.mp hy₀ with rfl|⟨y,hy,b,hb,rfl⟩
  · contradiction
  · rw [zero_sub,code_neg,code_smul _ (h.coeff_nz hb)]
    exact central hy
  · rw [sub_zero,code_smul _ (h.coeff_nz ha)]
    exact central hx
  by_cases he : x = y
  · subst y
    have hab : a-b ≠ 0 := sub_ne_zero.mpr (fun hab => hn (by rw [hab]))
    rw [←sub_smul,code_smul _ hab]
    exact central hx
  exact h.cross hx hy he ha hb

theorem Valid.directions (h : Valid q t) : (lines (shape q t)).card = 12 := by
  have hl := jamison_ungar (noncol q t)
  rw [h.card] at hl
  have hu := (card_le_card h.cover).trans (labels_le q)
  rw [←card_lines] at hu
  omega

theorem Valid.critical (h : Valid q t) : Critical (shape q t) :=
  ⟨noncol q t,by rw [h.card]; exact ⟨6,rfl⟩,by rw [h.directions,h.card]⟩

end Tripod

end Directions.Critical
