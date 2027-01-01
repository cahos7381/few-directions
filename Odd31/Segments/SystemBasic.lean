/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Complete systems of pairwise non-avoiding primitive segments. -/

namespace System

abbrev Edge := ℂ × ℂ

def color (e : Edge) := code (e.2-e.1)

def Primitive (P : Finset ℂ) (e : Edge) : Prop :=
  e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 ≠ e.2 ∧ ∀ z ∈ P, z ∉ openSegment ℝ e.1 e.2

/-- The closed segment $f$ meets the supporting line of $e$. -/
def Meets (e f : Edge) : Prop :=
  ∃ z ∈ _root_.segment ℝ f.1 f.2, turn e.1 e.2 z = 0

def Compatible (e f : Edge) : Prop := Meets e f ∨ Meets f e

/-- Each color occurs exactly once. Pairwise compatibility includes the
tautological self-pair, so the orientation chosen for an edge is immaterial. -/
structure Valid (P : Finset ℂ) (S : Finset Edge) : Prop where
  primitive : ∀ e ∈ S, Primitive P e
  compatible : ∀ e ∈ S, ∀ f ∈ S, Compatible e f
  injective : Set.InjOn color (S : Set Edge)
  complete : ∀ c ∈ codes P, ∃ e ∈ S, color e = c

end System

/-- A complete system of pairwise non-avoiding primitive segments in $P$. -/
def HasCompleteSystem (P : Finset ℂ) : Prop := ∃ S, System.Valid P S

namespace System

variable {P : Finset ℂ} {S : Finset Edge} {e f : Edge} {x y z : ℂ}

theorem Primitive.mem (h : Primitive P e) : color e ∈ codes P :=
  mem_codes.mpr ⟨_,h.2.1,_,h.1,h.2.2.1.symm,rfl⟩

theorem Primitive.swap (h : Primitive P e) : Primitive P e.swap := by
  refine ⟨h.2.1,h.1,h.2.2.1.symm,fun z hz => ?_⟩
  rw [Prod.fst_swap,Prod.snd_swap,openSegment_symm]
  exact h.2.2.2 z hz

theorem color_swap (e : Edge) : color e.swap = color e := code_sub_swap ..

theorem Valid.colors (h : Valid P S) : S.image color = codes P := by
  ext c
  constructor
  · intro hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    exact (h.primitive _ he).mem
  intro hc
  exact mem_image.mpr (h.complete c hc)

theorem Valid.card (h : Valid P S) : S.card = (lines P).card := by
  rw [card_lines,←h.colors,card_image_of_injOn h.injective]

theorem Valid.distinct (h : Valid P S) (he : e ∈ S) (hf : f ∈ S) (hn : e ≠ f) :
    color e ≠ color f := fun hc => hn (h.injective he hf hc)

theorem Compatible.symm (h : Compatible e f) : Compatible f e := Or.symm h

theorem Compatible.refl (e : Edge) : Compatible e e := by
  refine Or.inl ⟨_,left_mem_segment ..,?_⟩
  simp [turn,det]

theorem turn_swap_head (x y z : ℂ) : turn y x z = -turn x y z := by
  simp only [turn,det,Complex.sub_re,Complex.sub_im]
  ring

theorem Compatible.swap (h : Compatible e f) : Compatible e.swap f := by
  rcases h with ⟨z,hz,hh⟩|⟨z,hz,hh⟩
  · exact Or.inl ⟨z,hz,(turn_swap_head e.1 e.2 z).trans (by rw [hh,neg_zero])⟩
  exact Or.inr ⟨z,by rw [Prod.fst_swap,Prod.snd_swap,segment_symm];exact hz,hh⟩

end System

end Directions.Critical
