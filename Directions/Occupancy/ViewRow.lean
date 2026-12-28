module

public import Directions.Occupancy.ViewCut

/-!
# Ordered triples in a common slope bin for arbitrary observers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {P S O A B : Finset ℂ} {i j k L b : ℕ} {I : Finset ℕ} {p q : ℂ}

/-- The only required slopes are those from observers to anchors.
No general-position hypothesis is imposed on the observers. -/
structure Board (S P : Finset ℂ) (D : Finset ℝ) where
  g : Polygon S
  here : ∀ {p : ℂ} {i : ℕ}, p ∈ P → i < S.card → p ≠ g.v i → slope p (g.v i) ∈ D
  side : ∀ {p : ℂ} {i : ℕ}, p ∈ P → i < S.card → p ≠ g.v i → p.re ≠ (g.v i).re

structure Scene (S P : Finset ℂ) (R : Finset ℝ) extends Board S P R where
  sep : Set.InjOn re ↑P

def Scene.of_polygon (g : Polygon S) (hs : S ⊆ P) (h : Set.InjOn re ↑P) :
    Scene S P (slopeSet P) where
  g := g
  sep := h
  here := fun hp hi hn =>
    mem_image_of_mem chart (code_sub_mem (hs (g.mem _ hi)) hp hn.symm)
  side := fun hp hi hn hh => hn (h hp (hs (g.mem _ hi)) hh)

variable {D : Finset ℝ}

namespace Board

variable (a : Board S P D)

def index (p : ℂ) (i : ℕ) := rank D (slope p (a.g.v i))

abbrev Fits (L : ℕ) (p : ℂ) (i : ℕ) := a.g.Use p i ∧
  a.index p i/L = a.index p (i+1)/L ∧ a.index p (i+1)/L = a.index p (i+2)/L

def record (L : ℕ) (i : ℕ) (p : ℂ) : Key :=
  (a.index p i,a.index p (i+1)%L,a.index p (i+2)%L)

def row (B : Finset ℂ) (L i : ℕ) := (B.filter fun p => a.Fits L p i).image (a.record L i)

theorem few_losses (hp : p ∈ P) (hI : ∀ i ∈ I, i+2 < S.card) (hL : 0 < L) :
    (I.filter fun i => ¬a.Fits L p i).card ≤ 7 + D.card/L*4 := by
  obtain ⟨J,hJ,hf⟩ := borders a.g D hL p
  let B := J.image (fun k => k-1)
  have he := a.g.usable p hI
  have hu := card_filter_add_card_filter_not (s := I) (a.g.Use p)
  have hb : B.card ≤ J.card := card_image_le
  have hs : (I.filter fun i => ¬a.Fits L p i) ⊆
      (I.filter fun i => ¬a.g.Use p i) ∪ (J ∪ B) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    have hh := hI i hi
    by_contra hv
    simp only [mem_union,mem_filter,not_or,hi,true_and,not_not] at hv
    obtain ⟨h₀,h₁,h₂⟩ := hv.1
    apply hn
    refine ⟨hv.1,hf _ (by omega) (a.side hp (by omega) h₀) (a.side hp (by omega) h₁)
      (a.here hp (by omega) h₀) (a.here hp (by omega) h₁) hv.2.1,?_⟩
    exact hf _ hh (a.side hp (by omega) h₁) (a.side hp hh h₂)
      (a.here hp (by omega) h₁) (a.here hp hh h₂) (fun he =>
        hv.2.2 (mem_image.mpr ⟨i+1,he,rfl⟩))
  have h := (card_le_card hs).trans (card_union_le ..)
  have := card_union_le J B
  omega

theorem row_sub (hs : B ⊆ P) (hi : i+2 < S.card) (hL : 0 < L) :
    a.row B L i ⊆ Corners.box D.card L := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,h₁,_⟩ := mem_filter.mp hp
  exact mem_product.mpr ⟨mem_range.mpr (rank_lt (a.here (hs hp) (by omega) h₁.1)),
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL),mem_range.mpr (Nat.mod_lt _ hL)⟩⟩

end Board

theorem Scene.few_losses (a : Scene S P D) (hp : p ∈ P)
    (hI : ∀ i ∈ I, i+2 < S.card) (hL : 0 < L) :
    (I.filter fun i => ¬a.Fits L p i).card ≤ 7 + D.card/L*4 :=
  a.toBoard.few_losses hp hI hL

end Views

end Directions
