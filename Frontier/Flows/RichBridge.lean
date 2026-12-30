/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichLiftRow

/-!
# Passing short radial records to the lifted coordinates
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

structure Bridge (g : ℤ → ℤ → ℤ) (v u τ z c : ℤ → ℝ) (δ : ℝ)
    (n N B C H : ℕ) (Q F : ℤ → ℂ) : Prop where
  row : LiftRow g v u τ z c
  positive : 0 < δ
  scope : Outer g v z c δ n N C
  inj : Set.InjOn Q (Tail.axis n)
  read : Reads (Tail.axis n) Q F g
  short : Short (Incidence.dictionary τ c B C N) H

namespace Bridge

variable (h : Bridge g v u τ z c δ n N B C H Q F)
include h

theorem edge (hi : i ∈ Tail.axis n) (hj : j ∈ Tail.axis n)
    (hgap : Incidence.gap δ (marks v z i) (marks v z j))
    (hok : g i j ∉ unusual τ c 0 B N) :
    g i j ∈ legal τ c B C N ∧
    Edge (Incidence.coords v u z n Q) (Incidence.dictionary τ c B C N) (menu τ c B C N F)
      (Q i) (Q j) (tag τ c (g i j)) := by
  obtain ⟨ht,hc⟩ := h.scope hi hj hgap
  have he := apart h.positive hgap
  have hl : g i j ∈ legal τ c B C N :=
    mem_filter.mpr ⟨ht,fun hr => hok (mem_filter.mpr ⟨ht,hr⟩),hc⟩
  refine ⟨hl,h.row.chord h.inj hi hj he,mem_image_of_mem _ hl,?_⟩
  rw [h.read hi hj he]
  exact menu_mem hl

theorem different (hi : i ∈ Tail.axis n) (hj : j ∈ Tail.axis n)
    (hgap : Incidence.gap δ (marks v z i) (marks v z j)) : Q i ≠ Q j :=
  fun hh => apart h.positive hgap (h.inj hi hj hh)

theorem clean (hi : g a i ∈ legal τ c B C N)
    (h₁ : Incidence.gap δ (marks v z a) (marks v z i))
    (h₂ : Incidence.gap δ (marks v z a) (marks v z j))
    (he : Incidence.ray (marks v z a) (marks v z i) ≠ Incidence.ray (marks v z a) (marks v z j))
    (hb : g a j ∉ band B (g a i)) :
    Clean (Incidence.dictionary τ c B C N) H (tag τ c (g a i)) (tag τ c (g a j)) := by
  have hx := apart h.positive h₁
  have hy := apart h.positive h₂
  rw [h.row.ray_eq hx,h.row.ray_eq hy] at he
  exact h.short.clean (fun hh => hb (time_near hi hh)) he

theorem count (ha : a ∈ Tail.axis n) (hb : b ∈ Tail.axis n) (hd : d ∈ Tail.axis n)
    (he : e ∈ Tail.axis n)
    (hf : Fan δ (marks v z a) (marks v z b) (marks v z d) (marks v z e))
    (hab : g a b ∉ unusual τ c 0 B N)
    (had : g a d ∉ unusual τ c 0 B N ∪ band B (g a b))
    (hae : g a e ∉ unusual τ c 0 B N ∪ band B (g a b) ∪ band B (g a d))
    (hbd : g b d ∉ unusual τ c 0 B N)
    (hbe : g b e ∉ unusual τ c 0 B N)
    (hde : g d e ∉ unusual τ c 0 B N) :
    Configuration (Incidence.coords v u z n Q) ((Tail.axis n).image Q)
      (Incidence.dictionary τ c B C N) (menu τ c B C N F) H (package Q (a,b,d,e)) := by
  simp only [mem_union,not_or] at had hae
  obtain ⟨h₁,h₁'⟩ := h.edge ha hb hf.ab hab
  obtain ⟨h₂,h₂'⟩ := h.edge ha hd hf.ac had.1
  obtain ⟨_,h₃'⟩ := h.edge ha he hf.ad hae.1.1
  have h₄ := (h.edge hb hd hf.bc hbd).2
  have h₅ := (h.edge hb he hf.bd hbe).2
  have h₆ := (h.edge hd he hf.cd hde).2
  refine ⟨⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,mem_image_of_mem _ hd,mem_image_of_mem _ he,
    h.different ha hb hf.ab,h.different ha hd hf.ac,h.different ha he hf.ad,
    h.different hb hd hf.bc,h.different hb he hf.bd,h.different hd he hf.cd⟩,
    _,_,_,_,_,_,h₁',h₃',h₂',h₅,h₆,h₄,h.clean h₁ hf.ab hf.ad hf.right hae.1.2,?_,
    h.clean h₁ hf.ab hf.ac hf.left had.2⟩
  have hm := hf.ends
  rw [h.row.ray_eq (apart h.positive hf.ac),h.row.ray_eq (apart h.positive hf.ad)] at hm
  exact h.short.clean (fun hh => hae.2 (time_near h₂ hh.symm)) hm.symm

end Bridge

end Directions.BandGap.Lift.Rich
