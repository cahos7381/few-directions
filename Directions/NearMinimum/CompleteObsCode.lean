module

public import Directions.NearMinimum.Concentration
public import Directions.NearMinimum.DuoProducts

/-!
# Coding complete observation lists by triples of complex numbers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

abbrev Color := ℂ × ℂ × ℂ

def ink (a : Tri) (p : ℂ) : Color := (fan p a.a,fan p a.b,fan p a.c)
def label (T : ℕ → Tri) (e : ℕ × ℂ) := ink (T e.1) e.2
def sheet (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) := entries I (available P T)
def colors (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) := (sheet P I T).image (label T)
def data (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) :=
  observations I T (available P T)

theorem at_row : e ∈ sheet P I T ↔ e.1 ∈ I ∧ e.2 ∈ P ∧ e.2 ∉ (T e.1).pts := by
  rw [sheet,entry,available,mem_sdiff]

theorem recorded :
    (x,y,z) ∈ colors P I T ↔
      ∃ i ∈ I, ∃ p ∈ P, p ∉ (T i).pts ∧ ink (T i) p = (x,y,z) := by
  simp only [colors,mem_image,at_row,label,Prod.exists]
  grind

theorem ink_eq (hp : p ∉ a.pts) (hq : q ∉ b.pts) :
    a.rays p=b.rays q ↔ ink a p=ink b q := by
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside hp
  obtain ⟨h₄,h₅,h₆⟩ := Tri.outside hq
  simp only [Tri.rays,ink,fan,Prod.mk.injEq,
    ray_eq_iff (sub_ne_zero.mpr h₁.symm) (sub_ne_zero.mpr h₄.symm),
    ray_eq_iff (sub_ne_zero.mpr h₂.symm) (sub_ne_zero.mpr h₅.symm),
    ray_eq_iff (sub_ne_zero.mpr h₃.symm) (sub_ne_zero.mpr h₆.symm)]

theorem size (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) :
    (data P I T).card = (colors P I T).card := by
  rw [data,←entries_image]
  apply card_image_eq_of_fibers
  exact fun _ h _ h' => ink_eq (at_row.mp h).2.2 (at_row.mp h').2.2

theorem in_colors (hi : i ∈ I) (hp : p ∈ P) (hn : p ∉ (T i).pts) :
    ink (T i) p ∈ colors P I T := mem_image.mpr ⟨(i,p),at_row.mpr ⟨hi,hp,hn⟩,rfl⟩

structure Config (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) : Prop where
  gen : General P
  proper : ∀ i ∈ I, (T i).Proper P
  unique : Set.InjOn T ↑I

end CompleteViews

end Directions
