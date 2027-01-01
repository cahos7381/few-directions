/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemWitness

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! All primitive representatives of a tested direction, with either orientation permitted. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {x y z : ℂ} {d : ℕ} {p q u v : V} {S : List V}

variable {a e f : Stroke} {B : Finset Edge}

def pairs : List V → List Stroke
  | [] => []
  | p::S => S.map (Prod.mk p) ++ pairs S

theorem pairs_mem (hp : p ∈ S) (hq : q ∈ S) (hn : p ≠ q) :
    (p,q) ∈ pairs S ∨ (q,p) ∈ pairs S := by
  induction S with
  | nil => simp at hp
  | cons x S ih =>
    rcases List.mem_cons.mp hp with rfl|hp₁ <;> rcases List.mem_cons.mp hq with rfl|hq₁
    · contradiction
    · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨_,hq₁,rfl⟩))
    · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,hp₁,rfl⟩))
    rcases ih hp₁ hq₁ with h|h
    · exact Or.inl (List.mem_append_right _ h)
    exact Or.inr (List.mem_append_right _ h)

def Seen (d : ℕ) (B : Finset Edge) (e : Stroke) : Prop :=
  eval d e ∈ B ∨ (eval d e).swap ∈ B

theorem Seen.primitive (h : Seen d B e) (hc : Valid P B) : Primitive P (eval d e) := by
  rcases h with h|h
  · exact hc.primitive _ h
  exact (hc.primitive _ h).swap

theorem Seen.mem_compatible (h : Seen d B e) (hc : Valid P B)
    {b : Edge} (hb : b ∈ B) : Compatible (eval d e) b := by
  rcases h with h|h
  · exact hc.compatible _ h _ hb
  exact (hc.compatible _ h _ hb).swap

theorem Seen.compatible (h : Seen d B e) (hc : Valid P B)
    (k : Seen d B f) : Compatible (eval d e) (eval d f) := by
  rcases k with k|k
  · exact h.mem_compatible hc k
  exact (h.mem_compatible hc k).symm.swap.symm

theorem representative (hc : Valid (board d S) B) (hm : color (eval d a) ∈ codes (board d S)) :
    ∃ e ∈ pairs S, Inside e S ∧ Seen d B e ∧ color (eval d e) = color (eval d a) := by
  obtain ⟨⟨x,y⟩,he,hh⟩ := hc.complete _ hm
  obtain ⟨hx,hy,hn,_⟩ := hc.primitive _ he
  change x ∈ board d S at hx
  change y ∈ board d S at hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have hm : p ≠ q := by rintro rfl;exact hn rfl
  rcases pairs_mem hp hq hm with h|h
  · exact ⟨_,h,⟨hp,hq⟩,Or.inl he,hh⟩
  exact ⟨_,h,⟨hq,hp⟩,Or.inr he,(color_swap (eval d (p,q))).trans hh⟩

def direction (d : ℕ) (S : List V) (a : Stroke) :=
  onBoard S a && (vec a).live d

def choices (d : ℕ) (S : List V) (a : Stroke) : List Stroke :=
  (pairs S).filter fun e => !(vec e).independent d (vec a) && clear d S e

theorem available (hc : Valid (board d S) B) (hs : S.all V.good = true)
    (ha : direction d S a = true) :
    ∃ e ∈ choices d S a, Good e ∧ Seen d B e := by
  rw [direction,Bool.and_eq_true,onBoard_iff] at ha
  have h₁ := ha.1.good hs
  have h₂ := h₁.ne ha.2
  have hm : color (eval d a) ∈ codes (board d S) :=
    mem_codes.mpr ⟨_,mem_board ha.1.2,_,mem_board ha.1.1,h₂.symm,rfl⟩
  obtain ⟨e,he,hi,hb,hh⟩ := representative hc hm
  have hg := hi.good hs
  have hp := hb.primitive hc
  have hn := hp.2.2.1
  refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,hg,hb⟩
  rw [Bool.and_eq_true,clear_iff hi hs hn,Bool.not_eq_true',←Bool.not_eq_true]
  refine ⟨?_,hp⟩
  intro hz
  have hx := V.independent_sound hz
  rw [hg.vec_eval,h₁.vec_eval] at hx
  exact hx ((code_eq_iff_det (sub_ne_zero.mpr hn.symm) (sub_ne_zero.mpr h₂.symm)).mp hh)

end System


end Directions.Critical
