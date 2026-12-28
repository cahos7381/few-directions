module

public import Directions.Margin.ChordBoundLayers

/-!
# The bounds for contained polygons and two rotations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Universal

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

theorem roots_along_bound (hF : ¬round F) (hh : 0 < h) (hs : P ⊆ roots h) :
    BoundedPairs (P.image F) (alongBound h) := by
  intro r hr
  have hw := universal_layers (G:={1}) hF hr hh (by simp)
  have he : ({1} : Finset ℂ)*roots h = roots h := one_mul _
  rw [he] at hw
  exact (card_le_card (edges_mono (image_mono F hs) r)).trans (by simpa using hw)

theorem two_layer_bound (hF : ¬round F) (hh : 0 < h) (hg : ‖g‖ = 1)
    (hs : P ⊆ Turn.Petals.layers g h 2) :
    BoundedPairs (P.image F) (bothBound h) := by
  intro r hr
  have hw := universal_layers (G:={1,g}) hF hr hh (by simp [hg])
  have ht := hs.trans (two_layers_sub g h)
  have hk : ({1,g} : Finset ℂ).card ≤ 2 := card_le_two
  apply (card_le_card (edges_mono (image_mono F ht) r)).trans
  unfold bothBound
  generalize ({1,g} : Finset ℂ).card = k at hw hk
  interval_cases k <;> omega

theorem rooted_bound (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (alongBound (lines P).card) := by
  obtain ⟨F,hF⟩ := hf
  have ht := card_le_card hF
  rw [card_image_of_injective _ F.injective,roots_size] at ht
  have hp : 0 < (lines P).card := hn.trans ht
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => roots_unit hp (hF hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := roots_along_bound hr hp hF
  rwa [image_affine_symm] at hb

theorem rotated_bound (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (bothBound h) := by
  obtain ⟨g,F,hg,_,hs⟩ := hf
  have ht := two_layer_size hs
  rw [card_image_of_injective _ F.injective] at ht
  have hh : 0 < h := by omega
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => Turn.Petals.layers_unit hh hg _ (hs hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := two_layer_bound hr hh hg hs
  rwa [image_affine_symm] at hb

end Chord.Universal

end Directions
