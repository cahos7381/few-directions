module

public import Directions.NearMinimum.SpreadTable
public import Directions.Occupancy.RichHolder

/-!
# Recovering the full quadratic trace of a row event
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

/-- A record carries the entire trace in the ambient set, even when only
a smaller set of observers was used. -/
structure Traces (a : Diagram P I) (b : Table I R n q) (F : Finset (ℕ × ℂ))
    (O : Finset ℂ) (G : ℕ × ℂ → Finset ℂ) (H : ℕ) : Prop where
  sub : O ⊆ P
  events : F ⊆ b.events H
  large : ∀ e ∈ F, 5 ≤ b.hits e
  kind : ∀ e ∈ F, Rich.trace P (G e)
  core : ∀ e ∈ F, (a.d e.1).pts ⊆ G e
  cover : ∀ e ∈ F, b.hits e ≤ (G e ∩ O).card
  rigid : ∀ e ∈ F, ∀ f ∈ F, e.1=f.1 → G e = G f → e=f

theorem Chart.traces (a : Chart P I) (b : Table I (a.row U) n q)
    (hv : b.view = a.view) (hu : a.Clean U) (ho : O ⊆ P) (hs : ∀ i ∈ I, U i ⊆ O)
    (he : F ⊆ b.events H) (ht : ∀ e ∈ F, 5 ≤ b.hits e) :
    ∃ G, Traces a.toDiagram b F O G H := by
  have hr (e) (h : e ∈ F) := (b.event.mp (he h)).1
  let A := fun e : ℕ × ℂ => (U e.1).filter fun p => ST.Hit (b.change e.2) (a.point e.1 p)
  have ha (e) (h : e ∈ F) : b.hits e ≤ (A e).card := by
    rw [Table.hits,Table.lens,hv]
    exact a.line_size hu (hr _ h) _
  have hm (e) (h : e ∈ F) : 2 ≤ (A e).card := le_trans (by decide : 2 ≤ 5)
    ((ht _ h).trans (ha _ h))
  have hh (e) (h : e ∈ F) := a.line_trace (hr e h) (a.regular_line hu (hr e h) (hm e h))
  choose! Q hn hf hc using hh
  let G := fun e : ℕ × ℂ => locus P (Q e)
  have hz (e) (h : e ∈ F) : A e ⊆ G e ∩ O := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hh,h₁⟩ := hu _ (hr e h) _ hp
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hh,(hc _ h p hh h₁).mp hd⟩,hs _ (hr e h) hp⟩
  refine ⟨G,ho,he,ht,fun e h => Or.inl ⟨a.g.mono (locus_subset ..),Q e,hn _ h,rfl⟩,
    fun e h x hx => mem_filter.mpr ⟨Tri.mem (a.valid _ (hr _ h)) hx,hf _ h _ hx⟩,
    fun e h => (ha e h).trans (card_le_card (hz _ h)),?_⟩
  intro e he' f hf' hij heq
  have hother (p) (hp : p ∈ A e) : ST.Hit (b.change f.2) (a.point e.1 p) := by
    have hp' := (mem_inter.mp (hz e he' hp)).1
    rw [heq] at hp'
    obtain ⟨hh,hh'⟩ := mem_filter.mp hp'
    rw [hij]
    exact (hc _ hf' p hh (by rw [←hij];exact (hu _ (hr _ he') p (mem_filter.mp hp).1).2)).mpr hh'
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hm e he')
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
  obtain ⟨hm,hn⟩ := hu _ (hr _ he') _ h₁
  obtain ⟨hm',hn'⟩ := hu _ (hr _ he') _ h₃
  have ht' := ST.line_unique h₂ h₄ (hother x hx) (hother y hy)
    (fun h => hxy (a.inj_point (hr _ he') hm hm' hn hn' h))
  obtain ⟨_,h₅,h₆,_⟩ := b.event.mp (he he')
  obtain ⟨_,h₇,h₈,_⟩ := b.event.mp (he hf')
  rw [←hij] at h₈
  exact Prod.ext hij (b.change_inj _ (hr _ he') (mem_filter.mpr ⟨h₅,h₆⟩)
    (mem_filter.mpr ⟨h₇,h₈⟩) ht')

end Spread

end Views

end Directions
