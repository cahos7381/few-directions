module

public import Directions.Occupancy.TenthRecord

/-!
# Records indexed by a projected line and a triangle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}

variable {D : Finset ℝ} {P S O X : Finset ℂ} {p : ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}

namespace Scene

variable {a : Scene S P D} {b : Table I R n q}

structure Pull (a : Scene S P D) (b : Table I R n q) (E : Finset (ℕ × ℂ)) (O : Finset ℂ)
    (Q : ℕ × ℂ → Coeff) (A : ℕ × ℂ → Finset ℂ) (H : ℕ) : Prop where
  rows : ∀ i ∈ I, i+2 < S.card
  set : O ⊆ P
  events : E ⊆ b.events H
  many : ∀ e ∈ E, 2 ≤ (A e).card
  cover : ∀ e ∈ E, b.hits e ≤ (A e).card
  sub : ∀ e ∈ E, A e ⊆ O
  nz : ∀ e ∈ E, Q e ≠ 0
  vertex : ∀ e ∈ E, ∀ x ∈ a.tri e.1, eval x (Q e) = 0
  zero : ∀ e ∈ E, ∀ x ∈ A e, eval x (Q e) = 0
  identify : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → ∀ X ⊆ A e,
    2 ≤ X.card → (∀ x ∈ X, eval x (Q f) = 0) → e = f

theorem pullback (a : Scene S P D)
    (b : Table I (fun i => a.row (B i) L i) n q)
    (ho : O ⊆ P) (hi : ∀ i ∈ I, i+2 < S.card)
    (hb : ∀ i ∈ I, B i ⊆ O) (hc : ∀ i ∈ I, ∀ p ∈ B i, Loose.Clean a.g i p)
    (hv : b.view = look D L) (he : E ⊆ b.events H) (hm : ∀ e ∈ E, 2 ≤ b.hits e) :
    ∃ Q A, Pull a b E O Q A H := by
  have hr (e) (h : e ∈ E) := (b.event.mp (he h)).1
  have hs (e) (h : e ∈ E) := hi _ (hr e h)
  have hh (e) (h : e ∈ E) := quad_witness (a.x_diff (by have := hs e h; omega : e.1+1 < S.card))
    (a.g.oriented e.1 (e.1+1) (e.1+2) (by omega) (by omega) (hs e h)).ne' (b.change e.2)
  choose! Q hn _ hf using hh
  let A := fun e : ℕ × ℂ => ((B e.1).filter fun p => a.Fits L p e.1).filter
    (fun p => ST.Hit (b.change e.2) (a.reading L e.1 p))
  have ha (e) (h : e ∈ E) : b.hits e ≤ (A e).card := by
    apply le_trans _ (card_image_le (s := A e) (f := a.record L e.1))
    apply card_le_card
    intro t ht
    obtain ⟨ht,hu⟩ := mem_filter.mp ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    rw [hv] at hu
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hu⟩,rfl⟩
  have hcond (e) (h : e ∈ E) (p) (hp : p ∈ (B e.1).filter fun p => a.Fits L p e.1) :
      ST.Hit (b.change e.2) (a.reading L e.1 p) ↔ eval p (Q e) = 0 := by
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    rw [hf e h]
    exact a.condition (hs _ h) (ho (hb _ (hr e h) hp)) (hc _ (hr e h) _ hp) hp'
  refine ⟨Q,A,hi,ho,he,fun e h => (hm e h).trans (ha e h),ha,
    fun e h => (filter_subset ..).trans ((filter_subset ..).trans (hb _ (hr e h))),
    hn,?_,?_,?_⟩
  · intro e h x hx
    rw [hf e h]
    simp only [tri,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [quad,turn,det] <;> left <;> ring
  · intro e h x hx
    exact (hcond e h x (mem_filter.mp hx).1).mp (mem_filter.mp hx).2
  intro e he' f hf' hij X hx hx' hu
  have hv (p) (hp : p ∈ X) : ST.Hit (b.change f.2) (a.reading L e.1 p) := by
    rw [hij]
    apply (hcond f hf' p ?_).mpr (hu p hp)
    rw [←hij]
    exact (mem_filter.mp (hx hp)).1
  obtain ⟨x,hx₁,y,hy₁,hxy⟩ := one_lt_card.mp hx'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (hx hx₁)
  obtain ⟨h₃,h₄⟩ := mem_filter.mp (hx hy₁)
  have ht := a.reading_inj (hs e he') ((hb _ (hr e he')).trans ho) (hc _ (hr e he')) L
  have ht' := ST.line_unique h₂ h₄ (hv x hx₁) (hv y hy₁) (fun h => hxy (ht h₁ h₃ h))
  obtain ⟨_,h₅,h₆,_⟩ := b.event.mp (he he')
  obtain ⟨_,h₇,h₈,_⟩ := b.event.mp (he hf')
  rw [←hij] at h₈
  exact Prod.ext hij (b.change_inj _ (hr _ he') (mem_filter.mpr ⟨h₅,h₆⟩) (mem_filter.mpr ⟨h₇,h₈⟩) ht')

end Scene

end Views

end Directions
