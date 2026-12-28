module

public import Directions.Margin.ChordUniformAntipodal

/-!
# The centred equality example and its deletions have multiplicity at most seventy-six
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

theorem rim_fourth (hh : 0 < h) : rim h ⊆ roots (h*4) := by
  intro x hx
  rw [mem_roots (by positivity),pow_mul]
  rcases (mem_rim hh).mp hx with ha|ha
  · rw [ha,one_pow]
  rw [ha,pow_right_comm,I_pow_four,one_pow]

theorem centred_limit (hF : ¬round F) (ho : Odd h) (hs : P ⊆ model h) :
    BoundedPairs (P.image F) 76 := by
  have ha : NoOpposites (rim h) := fun _ hx => rim_no_opposite ho.pos ho hx
  have he := add_centre hF (Nat.mul_pos ho.pos (by decide)) ha (rim_fourth ho.pos)
  exact fun r hr => (card_le_card (edges_mono (image_mono F hs) r)).trans (he r hr)

theorem BoundedPairs.increase {c d : ℕ} (hc : BoundedPairs P c) (hd : c ≤ d) :
    BoundedPairs P d :=
  fun r hr => (hc r hr).trans hd

theorem model_unit_aux (hh : 0 < h) (hs : P ⊆ model h) (hx : x ∈ P)
    (hn : x ≠ 0) : ‖x‖ = 1 :=
  rim_unit hh ((mem_insert.mp (hs hx)).resolve_left hn)

theorem rooted_pairs (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (layerBound (lines P).card) := by
  obtain ⟨F,hF⟩ := hf
  have ht := card_le_card hF
  rw [card_image_of_injective _ F.injective,roots_size] at ht
  have hp : 0 < (lines P).card := hn.trans ht
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => roots_unit hp (hF hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := roots_limit hr hp hF
  rwa [image_affine_symm] at hb

theorem rotated_pairs (hf : RimSpectrum.Circular P h) (hn : 1 ≤ P.card) (ho : ¬OnRound P) :
    BoundedPairs P (4*layerBound h) := by
  obtain ⟨g,F,hg,_,hs⟩ := hf
  have ht := two_layer_size hs
  rw [card_image_of_injective _ F.injective] at ht
  have hh : 0 < h := by omega
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => Turn.Petals.layers_unit hh hg _ (hs hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := circular_limit hr hh hg hs
  rwa [image_affine_symm] at hb

theorem centred_pairs (hf : RimSpectrum.Central P h) (ho : ¬WithCentre P) :
    BoundedPairs P 76 := by
  obtain ⟨hh,D,hD,he⟩ := hf
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hs : P.image F ⊆ model h := by rw [hF]; exact deletion_subset ..
  have hz : 0 ∈ P.image F := by rw [hF]; exact zero_mem_deletion hh hD
  have hr : ¬round F.symm := by
    intro hr
    have h := centre_map hr hz (fun _ hx => model_unit_aux hh.pos hs hx)
    exact ho (by rwa [image_affine_symm] at h)
  have hb := centred_limit hr hh hs
  rwa [image_affine_symm] at hb

end Chord

end Directions
