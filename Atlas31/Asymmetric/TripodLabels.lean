/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.TripodBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Tripod

open Complex

def edges (q : ℝ) (x y : ℂ) : Finset ℂ :=
  {code (x-y),code (q • x-y),code (x-q • y)}

def labels (q : ℝ) : Finset ℂ :=
  axes.image code ∪ edges q 1 (-I) ∪ edges q (-I) (I-1) ∪ edges q (I-1) 1

variable {q t a b : ℝ} {x y z : ℂ}

theorem edges_le (q : ℝ) (x y : ℂ) : (edges q x y).card ≤ 3 := by
  have h₀ : (insert (code (q • x-y)) {code (x-q • y)} : Finset ℂ).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  exact (card_insert_le ..).trans (by omega)

theorem labels_le (q : ℝ) : (labels q).card ≤ 12 := by
  have hi : (axes.image code).card ≤ 3 := card_image_le.trans axes_card.le
  have h (V : Finset ℂ) (x y : ℂ) : (V ∪ edges q x y).card ≤ V.card + 3 :=
    (card_union_le ..).trans (Nat.add_le_add_left (edges_le q x y) _)
  exact (h ..).trans (Nat.add_le_add_right ((h ..).trans
    (Nat.add_le_add_right ((h ..).trans (Nat.add_le_add_right hi 3)) 3)) 3)

theorem central (hx : x ∈ axes) : code x ∈ labels q :=
  mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
    (Or.inl (mem_image_of_mem _ hx))))))

theorem edges_swap (q : ℝ) (x y : ℂ) : edges q x y = edges q y x := by
  ext z
  simp only [edges,mem_insert,mem_singleton]
  rw [code_sub_swap x y,code_sub_swap (q • x) y,code_sub_swap x (q • y)]
  exact or_congr_right or_comm

theorem include_edges (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y) :
    edges q x y ⊆ labels q := by
  have h₀ : edges q 1 (-I) ⊆ labels q :=
    fun _ h => mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h)))))
  have h₁ : edges q (-I) (I-1) ⊆ labels q :=
    fun _ h => mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h)))
  have h₂ : edges q (I-1) 1 ⊆ labels q := fun _ h => mem_union.mpr (Or.inr h)
  rcases axes_cases hx with rfl|rfl|rfl <;> rcases axes_cases hy with rfl|rfl|rfl <;>
    first | contradiction | assumption | rwa [edges_swap]

theorem third (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y) :
    ∃ z ∈ axes, x ≠ z ∧ y ≠ z ∧ x+y+z=0 := by
  have h : (1:ℂ) ≠ -I := by intro he; have := congrArg Complex.re he; simp at this
  have h' : (1:ℂ) ≠ I-1 := by intro he; have := congrArg Complex.im he; simp at this
  have h'' : -I ≠ I-1 := by intro he; have := congrArg Complex.re he; simp at this
  rcases axes_cases hx with rfl|rfl|rfl <;> rcases axes_cases hy with rfl|rfl|rfl
  · contradiction
  · exact ⟨_,axes_third,h',h'',by ring⟩
  · exact ⟨_,axes_negI,h,h''.symm,by ring⟩
  · exact ⟨_,axes_third,h'',h',by ring⟩
  · contradiction
  · exact ⟨_,axes_one,h.symm,h'.symm,by ring⟩
  · exact ⟨_,axes_negI,h''.symm,h,by ring⟩
  · exact ⟨_,axes_one,h'.symm,h.symm,by ring⟩
  · contradiction

theorem Valid.qnz (h : Valid q t) : q ≠ 0 := by linarith [h.grow]
theorem Valid.tnz (h : Valid q t) : t ≠ 0 := by linarith [h.scale]

theorem Valid.special (h : Valid q t) (hx : x ∈ axes) (hy : y ∈ axes) (hne : x ≠ y) :
    code (q • x + t • y) ∈ labels q := by
  obtain ⟨z,hz,hxz,_,he⟩ := third hx hy hne
  have he' : y = -x-z := by
    have hh : y = -(x+z) := eq_neg_of_add_eq_zero_left (by rw [←add_assoc,add_comm y x,he])
    rw [hh]; abel
  rcases h.branch with hq|hq|hq
  · have hh : q • x + t • y = (-t) • z := by
      rw [hq,←smul_add,eq_neg_of_add_eq_zero_left he,smul_neg,neg_smul]
    rw [hh,code_smul _ (neg_ne_zero.mpr h.tnz)]
    exact central hz
  · have hk : q*(q-t) = t := by linear_combination q*hq + t*h.law
    have hh : q • (q • x + t • y) = t • (x-q • z) := by
      rw [he',smul_sub,smul_neg,←add_sub_assoc,←sub_eq_add_neg,←sub_smul,
        smul_sub,smul_smul,hk,smul_sub,smul_smul,smul_smul,mul_comm q t]
    rw [←code_smul _ h.qnz,hh,code_smul _ h.tnz]
    exact include_edges hx hz hxz (by simp [edges])
  have hh : q • x + t • y = t • (x-z) := by
    rw [he',hq,add_smul,smul_sub,smul_neg,smul_sub]; abel
  rw [hh,code_smul _ h.tnz]
  exact include_edges hx hz hxz (by simp [edges])


end Tripod

end Directions.Critical
