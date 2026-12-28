module

public import Directions.Margin.ChordUniformRimLimit

/-!
# Explicit distance multiplicity bounds in all three odd-order cases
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

theorem odd_rooted_pairs (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬OnRound P)
    (hod : Odd (lines P).card) :
    BoundedPairs P 12 := by
  obtain ⟨F,hF⟩ := hf
  have ht := card_le_card hF
  rw [card_image_of_injective _ F.injective,roots_size] at ht
  have hp : 0 < (lines P).card := hn.trans ht
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => roots_unit hp (hF hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := odd_roots_limit hr hod hF
  rwa [image_affine_symm] at hb

theorem odd_rotated_pairs (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P)
    (hod : Odd h) :
    BoundedPairs P 56 := by
  obtain ⟨g,F,hg,_,hs⟩ := hf
  have ht := two_layer_size hs
  rw [card_image_of_injective _ F.injective] at ht
  have hh : 0 < h := by omega
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => Turn.Petals.layers_unit hh hg _ (hs hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := odd_circular_limit hr hod hg hs
  rwa [image_affine_symm] at hb

theorem odd_centred_pairs (hf : RimSpectrum.Central P h) (ho : ¬WithCentre P) :
    BoundedPairs P 32 := by
  obtain ⟨hh,D,hD,he⟩ := hf
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hs : P.image F ⊆ model h := by rw [hF]; exact deletion_subset ..
  have hz : 0 ∈ P.image F := by rw [hF]; exact zero_mem_deletion hh hD
  have hr : ¬round F.symm := by
    intro hr
    have h := centre_map hr hz (fun _ hx => model_unit_aux hh.pos hs hx)
    exact ho (by rwa [image_affine_symm] at h)
  have hb := odd_centred_limit hr hh hs
  rwa [image_affine_symm] at hb

end Chord

end Directions
