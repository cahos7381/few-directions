/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyHeavy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

/-- Unsigned areas based at the prescribed origin. -/
def Occurs (P : Finset ℂ) (a : ℝ) := ∃ x ∈ P, ∃ y ∈ P, |det x y| = a

structure Extrema (P : Finset ℂ) (a b : ℝ) : Prop where
  low : Occurs P a
  high : Occurs P b
  bounds : ∀ t, Occurs P t → t ≠ 0 → a ≤ t ∧ t ≤ b

theorem Match.occurs (h : Match P Q F) :
    Occurs Q (a * |det (F 1) (F I)|) ↔ Occurs P a := by
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    rw [←h.image] at hx hy
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    rw [h.det_eq,abs_mul] at he
    exact ⟨_,hx',_,hy',mul_right_cancel₀ (abs_ne_zero.mpr h.det_ne) he⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  exact ⟨_,h.mem hx,_,h.mem hy,by rw [h.det_eq,abs_mul]⟩

theorem Match.extrema {c d : ℝ} (h : Match P Q F)
    (h₁ : Extrema P a b) (h₂ : Extrema Q c d) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    a * |det (F 1) (F I)| = c ∧ b * |det (F 1) (F I)| = d := by
  let k := |det (F 1) (F I)|
  have hk : 0 < k := abs_pos.mpr h.det_ne
  have hl : c ≤ a*k := (h₂.bounds _ (h.occurs.mpr h₁.low) (mul_pos ha hk).ne').1
  have hu : b*k ≤ d := (h₂.bounds _ (h.occurs.mpr h₁.high) (mul_pos hb hk).ne').2
  have back (y : ℝ) (hy : Occurs Q y) (hp : 0<y) : a ≤ y/k ∧ y/k ≤ b := by
    apply h₁.bounds _ _ (div_pos hp hk).ne'
    apply h.occurs.mp
    rwa [show |det (F 1) (F I)|=k from rfl,div_mul_cancel₀ _ hk.ne']
  exact ⟨((le_div_iff₀ hk).mp (back _ h₂.low hc).1).antisymm hl,
    hu.antisymm ((div_le_iff₀ hk).mp (back _ h₂.high hd).2)⟩

theorem core_sign (hx : x ∈ doubled P) (hn : x ≠ 0) : x ∈ P ∨ -x ∈ P := by
  rcases mem_union.mp ((mem_insert.mp hx).resolve_left hn) with h|h
  · exact Or.inl h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact Or.inr (by simpa)

theorem Occurs.core (h : Occurs (doubled P) t) (ht : t ≠ 0) : Occurs P t := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  have hn : x ≠ 0 := by intro he;simp [he,det] at ht
  have hn' : y ≠ 0 := by intro he;simp [he,det] at ht
  rcases core_sign hx hn with hp|hp <;> rcases core_sign hy hn' with hq|hq
  all_goals refine ⟨_,hp,_,hq,?_⟩
  all_goals simp [det]
  all_goals exact abs_eq_abs.mpr (Or.inr (by ring))

theorem rows_occurs (h : Occurs (rowModel r m n) t) (ht : t ≠ 0) :
    t ∈ halves m n ∨ ∃ i < r, ∃ j < r, t = |(i:ℝ)-j| := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h.core ht
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    simp [det] at ht
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    left
    simpa [det,spoke,abs_of_pos (Pos.halves _ _ _ ha)] using ha
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    left
    simpa [det,spoke,abs_of_pos (Pos.halves _ _ _ hb)] using hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact Or.inr ⟨i,mem_range.mp hi,j,mem_range.mp hj,by simp [det,spoke]⟩

end FamilyKey

end Directions.Critical
