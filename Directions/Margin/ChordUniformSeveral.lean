module

public import Directions.Margin.ChordUniformParity

/-!
# Linear multiplicity constants for any number of rotated layers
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

theorem layer_image_limit (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    {q : ℂ × ℂ} (ha : ‖q.1‖ = 1) (hb : ‖q.2‖ = 1) :
    (layerImage F h r q).card ≤ layerBound h :=
  card_image_le.trans (layer_limit hF hr hh ha hb
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2))

theorem layers_limit (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) :
    (edges ((G * roots h).image F) r).card ≤ G.card * G.card * (layerBound h) := by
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
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _q ∈ G ×ˢ G, layerBound h := sum_le_sum (fun q hq =>
      layer_image_limit hF hr hh (hu _ (mem_product.mp hq).1) (hu _ (mem_product.mp hq).2))
    _ = _ := by simp

theorem roots_limit (hF : ¬round F) (hh : 0 < h) (hs : P ⊆ roots h) :
    BoundedPairs (P.image F) (layerBound h) := by
  intro r hr
  have hw := layers_limit (G:={1}) hF hr hh (by simp)
  have he : ({1} : Finset ℂ)*roots h = roots h := one_mul _
  rw [he,card_singleton,one_mul,one_mul] at hw
  exact (card_le_card (edges_mono (image_mono F hs) r)).trans hw

theorem circular_limit (hF : ¬round F) (hh : 0 < h) (hg : ‖g‖ = 1)
    (hs : P ⊆ Turn.Petals.layers g h 2) : BoundedPairs (P.image F) (4*layerBound h) := by
  intro r hr
  have hw := layers_limit (G:={1,g}) hF hr hh (by simp [hg])
  have ht := hs.trans (two_layers_sub g h)
  have hk : ({1,g} : Finset ℂ).card ≤ 2 := card_le_two
  exact (card_le_card (edges_mono (image_mono F ht) r)).trans
    (hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hk)))

end Chord

end Directions
