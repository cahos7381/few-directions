module

public import Directions.Margin.ChordUniformSeveral

/-!
# Sharper bounds when the rim has no pair of opposite vertices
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

theorem no_opposite_bound (hF : ¬round F) (hh : 0 < h) (hp : NoOpposites P)
    (hs : P ⊆ roots h) : BoundedPairs (P.image F) 72 := by
  intro r hr
  let s := (P ×ˢ P).filter (fun p => ‖F p.1 - F p.2‖ = r)
  have ht : edges (P.image F) r ⊆ s.image (fun p => (F p.1,F p.2)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,_,he⟩ := mem_edges.mp h
    change x ∈ _ at hx
    change y ∈ _ at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(z,w),mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,he⟩,rfl⟩
  have hx : ∀ p ∈ s, p.1 ∈ P := fun p he => (mem_product.mp (mem_filter.mp he).1).1
  have hy : ∀ p ∈ s, p.2 ∈ P := fun p he => (mem_product.mp (mem_filter.mp he).1).2
  have he : ∀ p ∈ s, ‖F (1*p.1) - F (1*p.2)‖ = r := by
    intro p he
    rw [one_mul,one_mul]
    exact (mem_filter.mp he).2
  have hl := layer_coordinates hF hr hh norm_one norm_one (fun p h => hs (hx p h))
    (fun p h => hs (hy p h)) he
  rw [single_cover hp hx (fun p h => unit_ne (roots_unit hh (hs (hx p h))))
    (fun p h => unit_ne (roots_unit hh (hs (hy p h))))] at hl
  exact (card_le_card ht).trans (card_image_le.trans hl)

theorem two_radii (hF : ¬round F) (hp : NoOpposites P) (hu : ∀ x ∈ P, ‖x‖ = 1)
    (he : ∀ x ∈ P, ‖F x - F 0‖ = r) : P.card ≤ 2 := by
  have ht : Set.InjOn (fun x : ℂ => x^2) (P : Set ℂ) :=
    fun _ hx _ hy h => hp.squares hx hy h
  rw [← card_image_of_injOn ht]
  apply quadratic_fibre (B:=mean F - ↑(r^2)) (C:=conj (tilt F)) (tilt_ne hF)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact radial_eq F (hu x hx) (he x hx)

theorem add_centre (hF : ¬round F) (hh : 0 < h) (hp : NoOpposites P)
    (hs : P ⊆ roots h) : BoundedPairs ((insert 0 P).image F) 76 := by
  intro r hr
  let X := P.filter (fun x => ‖F x - F 0‖ = r)
  have hn : NoOpposites X :=
    fun x hx h => hp x (mem_filter.mp hx).1 (mem_filter.mp h).1
  have ht : X.card ≤ 2 := two_radii (r:=r) hF hn
    (fun _ hx => roots_unit hh (hs (mem_filter.mp hx).1)) (fun _ hx => (mem_filter.mp hx).2)
  have hw := no_opposite_bound hF hh hp hs r hr
  exact (card_le_card (edges_insert F P r)).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add hw (card_image_le.trans ht)))
    (card_image_le.trans ht)))

end Chord

end Directions
