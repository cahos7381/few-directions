module

public import Directions.Margin.ChordMapLayer

/-!
# Ordered pairs at a given length in several regular layers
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

def edges (P : Finset ℂ) (r : ℝ) : Finset (ℂ × ℂ) :=
  P.offDiag.filter fun p => ‖p.1 - p.2‖ = r

theorem mem_edges {p : ℂ × ℂ} :
    p ∈ edges P r ↔ p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2 ∧ ‖p.1-p.2‖ = r := by
  simp [edges,mem_offDiag,and_assoc]

def layerImage (F : PlaneMap) (h : ℕ) (r : ℝ) (q : ℂ × ℂ) : Finset (ℂ × ℂ) :=
  (((roots h) ×ˢ (roots h)).filter fun p => ‖F (q.1*p.1)-F (q.2*p.2)‖ = r).image
    (fun p => (F (q.1*p.1),F (q.2*p.2)))

theorem layer_image_bound (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    {q : ℂ × ℂ} (ha : ‖q.1‖ = 1) (hb : ‖q.2‖ = 1) :
    (layerImage F h r q).card ≤ 2 * Biquad.torusBound :=
  card_image_le.trans (layer_pairs hF hr hh ha hb
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2))

theorem layers_edges (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) :
    (edges ((G * roots h).image F) r).card ≤ G.card * G.card * (2 * Biquad.torusBound) := by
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
    _ ≤ ∑ _q ∈ G ×ˢ G, 2 * Biquad.torusBound := sum_le_sum (fun q hq =>
      layer_image_bound hF hr hh (hu _ (mem_product.mp hq).1) (hu _ (mem_product.mp hq).2))
    _ = _ := by simp

end Chord

end Directions
