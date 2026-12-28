module

public import Directions.Margin.ChordMapMultiset

/-!
# Allowing a common centre in addition to any number of layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

variable {G : Finset ℂ}

theorem edges_insert (F : PlaneMap) (P : Finset ℂ) (r : ℝ) :
    let X := P.filter (fun x => ‖F x-F 0‖ = r)
    edges ((insert 0 P).image F) r ⊆ edges (P.image F) r ∪
      X.image (fun x => (F x,F 0)) ∪ X.image (fun x => (F 0,F x)) := by
  intro X
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,hn,he⟩ := mem_edges.mp hp
  change x ∈ _ at hx
  change y ∈ _ at hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  change ‖F s - F t‖ = r at he
  rcases mem_insert.mp hs with rfl|hs <;> rcases mem_insert.mp ht with rfl|ht
  · exact False.elim (hn rfl)
  · rw [norm_sub_rev] at he
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩,rfl⟩))
  · exact mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inr (mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,he⟩,rfl⟩))))
  exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_edges.mpr
    ⟨mem_image_of_mem F hs,mem_image_of_mem F ht,hn,he⟩))))

theorem edges_mono (h : P ⊆ S) (r : ℝ) : edges P r ⊆ edges S r := by
  intro p hp
  obtain ⟨hx,hy,ht⟩ := mem_edges.mp hp
  exact mem_edges.mpr ⟨h hx,h hy,ht⟩

theorem layer_multiplicity (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) (hs : P ⊆ insert 0 (G * roots h)) :
    (edges (P.image F) r).card ≤ G.card * G.card * (2 * Biquad.torusBound) + 8 := by
  have hi : ∀ x ∈ G * roots h, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    simp [hu a ha,roots_unit hh hb]
  let X := (G * roots h).filter (fun x => ‖F x - F 0‖ = r)
  have ht : X.card ≤ 4 := four_radii (P:=X) (r:=r) hF
    (fun _ hx => hi _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  have hp := card_le_card ((edges_mono (image_mono (f:=F) hs) r).trans
    (edges_insert F (G * roots h) r))
  rw [show (8:ℕ) = 4+4 by decide,← add_assoc]
  exact hp.trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add (layers_edges hF hr hh hu) (card_image_le.trans ht)))
    (card_image_le.trans ht)))

end Chord

end Directions
