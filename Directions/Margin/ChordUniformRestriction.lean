module

public import Directions.Margin.ChordUniformCentred

/-!
# Explicit finite estimates when a large fraction lies on a conic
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
variable {A : Finset ℂ}

theorem principal_of_large_conic (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card) :
    Chief P 2 := by
  apply RimSpectrum.principal
  apply Corners.conic_rigid hg hs (by omega) hc (by omega)
  have ht : 20*(2*A.card-(lines P).card) ≥ 3*P.card := by omega
  have hp : 300 ≤ 2*A.card-(lines P).card := by omega
  have hl : 18*(lines P).card < 300*(2*A.card-(lines P).card) := by omega
  rw [sq]
  exact hl.trans_le (Nat.mul_le_mul_right _ hp)

theorem principal_form (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card) :
    ∃ F : PlaneMap, Form (P.image F) (lines P).card := by
  have hp (F : PlaneMap) : (P.image F).card = P.card := card_image_of_injective _ F.injective
  by_cases ht : fits P
  · obtain ⟨F,hF⟩ := ht
    exact ⟨F,regular_form hF (by rwa [hp]) (by rwa [hp])⟩
  obtain ⟨h,he,hh⟩ := RimSpectrum.obstruction hg hn hm hc ht
  rw [he] at hm ⊢
  rcases hh with ⟨g,F,hu,hd,hs⟩|⟨ho,D,hD,heq⟩
  · exact ⟨F,circular_form hs hu hd (by rwa [hp]) (by rwa [hp])⟩
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp heq
  exact ⟨F,centre_form ho (by rw [hF];exact zero_mem_deletion ho hD)
    (by rw [hF];exact deletion_subset ..) (by rwa [hp]) (by rwa [hp])⟩

theorem principal_bound (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card)
    (hr : ¬OnRound P) (hw : ¬WithCentre P) : BoundedPairs P 576 := by
  by_cases ht : fits P
  · exact (rooted_pairs ht (by omega) hr).increase ((layer_bound_le _).trans (by decide))
  obtain ⟨h,_,hi|hi⟩ := RimSpectrum.obstruction hg hn hm hc ht
  · exact (rotated_pairs hi (by omega) hr).increase (Nat.mul_le_mul_left 4 (layer_bound_le h))
  exact (centred_pairs hi hw).increase (by decide)

theorem principal_distance (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card) :
    Alternatives P (lines P).card 576 := by
  obtain ⟨F,hf⟩ := principal_form hg hc hn hm
  rcases alternatives_of_form hf with ha|hb|⟨ht,_,_⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  obtain ⟨hr,hw⟩ := thin_excludes (by omega) ht
  have hp := principal_bound hg hc hn hm hr hw
  exact Or.inr (Or.inr ⟨ht,hp,quadratic_count hp⟩)

end Chord

end Directions
