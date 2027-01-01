/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemMissing

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Two forced omissions from finitely many inconsistent direction lists. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {x y z : ℂ} {d : ℕ} {p q u v : V} {S : List V}

variable {a e f : Stroke} {A : List Stroke} {C : List (List Stroke)} {B : Finset Edge}

/-- Each label in the first row is absent from some other row. -/
def disjointLabels (d : ℕ) (A : List Stroke) (C : List (List Stroke)) :=
  A.all fun a => C.any fun R => R.all fun b => (vec a).independent d (vec b)

theorem blocked_member (h : blocked d S A = true) (ha : a ∈ A) :
    Good a ∧ (eval d a).1 ≠ (eval d a).2 ∧ color (eval d a) ∈ codes (board d S) := by
  simp only [blocked,Bool.and_eq_true] at h
  have ht := List.all_eq_true.mp h.1.2 a ha
  rw [direction,Bool.and_eq_true,onBoard_iff] at ht
  have h₁ := ht.1.good h.1.1
  have h₂ := h₁.ne ht.2
  exact ⟨h₁,h₂,mem_codes.mpr ⟨_,mem_board ht.1.2,_,mem_board ht.1.1,h₂.symm,rfl⟩⟩

theorem Partial.missing_two (hc : Partial (board d S) B) (h : blocked d S A = true)
    (hb : ∀ R ∈ C, blocked d S R = true) (hd : disjointLabels d A C = true) :
    B.card + 2 ≤ (lines (board d S)).card := by
  obtain ⟨a,ha,ha'⟩ := hc.missing h
  obtain ⟨R,hr,hr'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd _ ha)
  obtain ⟨b,ht,ht'⟩ := hc.missing (hb R hr)
  obtain ⟨ha₁,ha₂,ha₃⟩ := blocked_member h ha
  obtain ⟨hb₁,hb₂,hb₃⟩ := blocked_member (hb R hr) ht
  have hh := V.independent_sound (List.all_eq_true.mp hr' _ ht)
  rw [ha₁.vec_eval,hb₁.vec_eval] at hh
  have hn : color (eval d a) ≠ color (eval d b) :=
    fun he => hh ((code_eq_iff_det (sub_ne_zero.mpr ha₂.symm) (sub_ne_zero.mpr hb₂.symm)).mp he)
  have hg : 1 < (codes (board d S) \ B.image color).card :=
    one_lt_card.mpr ⟨_,mem_sdiff.mpr ⟨ha₃,ha'⟩,_,mem_sdiff.mpr ⟨hb₃,ht'⟩,hn⟩
  rw [card_sdiff_of_subset hc.colors,card_image_of_injOn hc.injective,←card_lines] at hg
  omega

theorem HasSize.missing_two {q : Spec} {n : ℕ} (hc : HasSize (Atlas.model q) n)
    (h : blocked q.1 (vectors q) A = true)
    (hb : ∀ R ∈ C, blocked q.1 (vectors q) R = true)
    (hd : disjointLabels q.1 A C = true) :
    n + 2 ≤ (lines (Atlas.model q)).card := by
  rw [←eq_model] at hc ⊢
  obtain ⟨B,hh,rfl⟩ := hc
  exact hh.missing_two h hb hd

end System


end Directions.Critical
