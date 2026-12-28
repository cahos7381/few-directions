module

public import Directions.Margin.ChordUniformSeparated

/-!
# Explicit distance bounds for the three outcomes of the classification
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

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}
theorem roots_along_bound (hF : ¬round F) (hh : 0 < h) (hs : P ⊆ roots h) :
    BoundedPairs (P.image F) (alongBound h) := by
  intro r hr
  have ha : separated {1} h := by
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    exact fun h => (h rfl).elim
  have hw := separated_layers (G:={1}) hF hr hh (by simp) ha
  have he : ({1} : Finset ℂ)*roots h = roots h := one_mul _
  rw [he] at hw
  exact (card_le_card (edges_mono (image_mono F hs) r)).trans (by simpa using hw)

theorem two_separated (hd : Shapes.Distinct (g^h) 4) : separated {1,g} h := by
  intro a ha b hb hn
  have ht := hd 2 (by decide) (by decide)
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hn rfl).elim
  · simpa [one_div] using ht
  · simpa using ht
  · exact (hn rfl).elim

theorem circular_separated_bound (hF : ¬round F) (hh : 0 < h) (hg : ‖g‖ = 1)
    (hd : Shapes.Distinct (g^h) 4) (hs : P ⊆ Turn.Petals.layers g h 2) :
    BoundedPairs (P.image F) (bothBound h) := by
  intro r hr
  have hw := separated_layers (G:={1,g}) hF hr hh (by simp [hg]) (two_separated hd)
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
  obtain ⟨g,F,hg,hd,hs⟩ := hf
  have ht := two_layer_size hs
  rw [card_image_of_injective _ F.injective] at ht
  have hh : 0 < h := by omega
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => Turn.Petals.layers_unit hh hg _ (hs hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := circular_separated_bound hr hh hg hd hs
  rwa [image_affine_symm] at hb

end Chord

end Directions
