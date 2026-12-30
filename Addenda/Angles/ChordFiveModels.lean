module

public import Addenda.Angles.ChordFiveLayers

/-!
# One and two odd layers in Euclidean coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Five

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

theorem root_limit (hl : Limit k) (hF : ¬round F) (ho : Odd h) (hs : P ⊆ roots h) :
    BoundedPairs (P.image F) (2*k) := by
  intro r hr
  have hw := many hl (G:={1}) hF hr ho (by simp)
  have he : ({1} : Finset ℂ)*roots h = roots h := one_mul _
  rw [he,card_singleton,one_mul,one_mul,mul_one] at hw
  exact (card_le_card (edges_mono (image_mono F hs) r)).trans (by omega)

theorem two_limit (hl : Limit k) (hF : ¬round F) (ho : Odd h) (hg : ‖g‖ = 1)
    (hs : P ⊆ Turn.Petals.layers g h 2) : BoundedPairs (P.image F) (4*k+32) := by
  intro r hr
  have hw := many hl (G:={1,g}) hF hr ho (by simp [hg])
  have ht := hs.trans (two_layers_sub g h)
  have hk : ({1,g} : Finset ℂ).card ≤ 2 := card_le_two
  apply (card_le_card (edges_mono (image_mono F ht) r)).trans
  generalize ({1,g} : Finset ℂ).card = j at hw hk
  interval_cases j <;> simp only [mul_zero,mul_one,mul_two] at hw <;> omega

theorem rooted (hl : Limit k) (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬OnRound P)
    (hod : Odd (lines P).card) : BoundedPairs P (2*k) := by
  obtain ⟨F,hF⟩ := hf
  have ht := card_le_card hF
  rw [card_image_of_injective _ F.injective,roots_size] at ht
  have hp : 0 < (lines P).card := hn.trans ht
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => roots_unit hp (hF hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := root_limit hl hr hod hF
  rwa [image_affine_symm] at hb

theorem rotated (hl : Limit k) (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P)
    (hod : Odd h) : BoundedPairs P (4*k+32) := by
  obtain ⟨g,F,hg,_,hs⟩ := hf
  have ht := two_layer_size hs
  rw [card_image_of_injective _ F.injective] at ht
  have hh : 0 < h := by omega
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => Turn.Petals.layers_unit hh hg _ (hs hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := two_limit hl hr hod hg hs
  rwa [image_affine_symm] at hb

end Chord.Five

end Directions
