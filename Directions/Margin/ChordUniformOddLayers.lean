module

public import Directions.Margin.ChordUniformOdd

/-!
# Odd-order unions of any number of regular polygons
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

theorem odd_image_limit (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    {q : ℂ × ℂ} (ha : ‖q.1‖ = 1) (hb : ‖q.2‖ = 1) :
    (layerImage F h r q).card ≤ if q.1=q.2 then 12 else 16 :=
  card_image_le.trans (odd_layer hF hr ho ha hb
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2))

theorem odd_layers (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) :
    (edges ((G * roots h).image F) r).card + 4*G.card ≤ G.card * G.card * 16 := by
  have hs : edges ((G * roots h).image F) r ⊆ (G ×ˢ G).biUnion (layerImage F h r) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,_,he⟩ := mem_edges.mp hp
    change x ∈ _ at hx
    change y ∈ _ at hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,z,hz,rfl⟩ := mem_mul.mp hs
    obtain ⟨b,hb,w,hw,rfl⟩ := mem_mul.mp ht
    exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_image.mpr
      ⟨(z,w),mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,he⟩,rfl⟩⟩
  have hd := (card_le_card hs).trans card_biUnion_le
  have hk : (edges ((G * roots h).image F) r).card ≤
      ∑ q ∈ G ×ˢ G, (if q.1=q.2 then 12 else 16) :=
    hd.trans (sum_le_sum (fun q hq =>
      odd_image_limit hF hr ho (hu _ (mem_product.mp hq).1) (hu _ (mem_product.mp hq).2)))
  have he : ∑ q ∈ G ×ˢ G, (if q.1=q.2 then 4 else 0) = 4 * G.card := by
    rw [sum_product]
    simp only [sum_ite_eq]
    simp [mul_comm]
  rw [← he]
  apply (Nat.add_le_add_right hk _).trans
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _q ∈ G ×ˢ G, 16 := sum_le_sum (fun q _ => by split <;> decide)
    _ = _ := by simp

theorem odd_roots_limit (hF : ¬round F) (ho : Odd h) (hs : P ⊆ roots h) :
    BoundedPairs (P.image F) 12 := by
  intro r hr
  have hw := odd_layers (G:={1}) hF hr ho (by simp)
  have he : ({1} : Finset ℂ)*roots h = roots h := one_mul _
  rw [he,card_singleton,one_mul,one_mul] at hw
  exact (card_le_card (edges_mono (image_mono F hs) r)).trans (by omega)

theorem odd_circular_limit (hF : ¬round F) (ho : Odd h) (hg : ‖g‖ = 1)
    (hs : P ⊆ Turn.Petals.layers g h 2) : BoundedPairs (P.image F) 56 := by
  intro r hr
  have hw := odd_layers (G:={1,g}) hF hr ho (by simp [hg])
  have ht := hs.trans (two_layers_sub g h)
  have hk : ({1,g} : Finset ℂ).card ≤ 2 := card_le_two
  apply (card_le_card (edges_mono (image_mono F ht) r)).trans
  generalize ({1,g} : Finset ℂ).card = k at hw hk
  interval_cases k <;> omega

end Chord

end Directions
