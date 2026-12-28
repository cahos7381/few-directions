module

public import Directions.Margin.ChordFourCoordinates

/-!
# Equal distances in arbitrary subsets of two rotated polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Four

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Universal hiding frequency frequency_bounds FrequencyLaw frequency_principal principal_frequency_law conic_frequency_law uniform_frequency_law


theorem four_edges (hF : ¬round F) (hh : 0 < h) (hg : ‖g‖ = 1) (hs : P ⊆ layers g h 2) :
    BoundedPairs (P.image F) 264 := by
  by_cases ht : g^(8*h) = 1
  · exact (torsion_multiplicity hF hh (by omega) ht hs).increase (by decide)
  intro r hr
  let s := (P ×ˢ P).filter fun p => ‖F p.1 - F p.2‖ = r
  have hp : s ⊆ P ×ˢ P := filter_subset _ _
  have hsub : edges (P.image F) r ⊆ s.image (fun p => (F p.1,F p.2)) := by
    rintro ⟨x,y⟩ hw
    obtain ⟨hx,hy,_,he⟩ := mem_edges.mp hw
    change x ∈ _ at hx
    change y ∈ _ at hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,he⟩,rfl⟩
  have hc := four_coords hF hr hh hg ht hs hp (fun _ he => (mem_filter.mp he).2)
  have he := double_cover (s:=s)
    (fun _ hx => unit_ne (layers_unit hh hg _ (hs (mem_product.mp (hp hx)).1)))
    (fun _ hx => unit_ne (layers_unit hh hg _ (hs (mem_product.mp (hp hx)).2)))
  exact (card_le_card hsub).trans (card_image_le.trans (he.trans (Nat.mul_le_mul_left 2 hc)))

theorem rotated (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P 264 := by
  obtain ⟨g,F,hg,_,hs⟩ := hf
  have ht := two_layer_size hs
  rw [card_image_of_injective _ F.injective] at ht
  have hh : 0 < h := by omega
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => layers_unit hh hg _ (hs hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := four_edges hr hh hg hs
  rwa [image_affine_symm] at hb

end Chord.Four

end Directions
