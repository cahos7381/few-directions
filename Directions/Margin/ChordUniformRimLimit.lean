module

public import Directions.Margin.ChordUniformRimPhase

/-!
# The non-round centred model has at most thirty-two ordered pairs at each distance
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

theorem rim_limit (hF : ¬round F) (ho : Odd h) :
    BoundedPairs ((rim h).image F) 28 := by
  have hp : NoOpposites (rim h) := fun _ hx => rim_no_opposite ho.pos ho hx
  intro r hr
  let s := ((rim h) ×ˢ (rim h)).filter (fun p => ‖F p.1 - F p.2‖ = r)
  have ht : edges ((rim h).image F) r ⊆ s.image (fun p => (F p.1,F p.2)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,_,he⟩ := mem_edges.mp hxy
    change x ∈ _ at hx
    change y ∈ _ at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(z,w),mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,he⟩,rfl⟩
  have hx : ∀ p ∈ s, p.1 ∈ (rim h) := fun p he => (mem_product.mp (mem_filter.mp he).1).1
  have hy : ∀ p ∈ s, p.2 ∈ (rim h) := fun p he => (mem_product.mp (mem_filter.mp he).1).2
  have hl := rim_coordinates hF hr ho hx hy (fun _ h => (mem_filter.mp h).2)
  rw [single_cover hp hx (fun p h => unit_ne (rim_unit ho.pos (hx p h)))
    (fun p h => unit_ne (rim_unit ho.pos (hy p h)))] at hl
  exact (card_le_card ht).trans (card_image_le.trans hl)

theorem odd_centred_full (hF : ¬round F) (ho : Odd h) :
    BoundedPairs ((model h).image F) 32 := by
  have hp : NoOpposites (rim h) := fun _ hx => rim_no_opposite ho.pos ho hx
  intro r hr
  let X := (rim h).filter (fun x => ‖F x - F 0‖ = r)
  have hn : NoOpposites X :=
    fun x hx h => hp x (mem_filter.mp hx).1 (mem_filter.mp h).1
  have ht : X.card ≤ 2 := two_radii (r:=r) hF hn
    (fun _ hx => rim_unit ho.pos (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  have hw := rim_limit hF ho r hr
  exact (card_le_card (edges_insert F (rim h) r)).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add hw (card_image_le.trans ht)))
    (card_image_le.trans ht)))

theorem odd_centred_limit (hF : ¬round F) (ho : Odd h) (hs : P ⊆ model h) :
    BoundedPairs (P.image F) 32 := by
  exact fun r hr => (card_le_card (edges_mono (image_mono F hs) r)).trans
    (odd_centred_full hF ho r hr)

end Chord

end Directions
