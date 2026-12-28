module

public import Directions.Conic.RimSpectrumEllipse

/-!
# The two exceptional families and a converse to the principal conic criterion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimSpectrum

open scoped Classical Pointwise
open Wiring Wiring.Sectors Turn Turn.Petals Jet Corners
variable {n m h : ℕ} {P A : Finset ℂ} {p g : ℂ} {F : PlaneMap}

theorem principal_ellipse (he : OnEllipse P) : Chief P 2 :=
  ⟨P,Subset.rfl,he.onConic,by omega,fun _ hs _ _ => hs⟩

theorem principal_centre (he : CentredEllipse P p) (hp : p∈P) : Chief P 2 := by
  obtain ⟨F,h0,hu⟩ := he
  have ha : OnEllipse (P.erase p) :=
    ⟨F, fun x hx => hu x (mem_erase.mp hx).2 (mem_erase.mp hx).1⟩
  refine ⟨P.erase p,erase_subset ..,ha.onConic,by rw [card_erase_of_mem hp];omega,?_⟩
  intro B hs hb hn x hx
  refine mem_erase.mpr ⟨?_,hs hx⟩
  rintro rfl
  apply not_onConic_of_five (S:=(B.erase x).image F) _ _ _
    (show 0 ∈ B.image F from h0 ▸ mem_image_of_mem F hx) (hb.image_affine F)
  · rw [card_image_of_injective _ F.injective,card_erase_of_mem hx]
    omega
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hu _ (hs (mem_erase.mp hy).2) (mem_erase.mp hy).1
  · exact image_mono _ (erase_subset ..)

theorem principal (he : EllipseOrCentre P) : Chief P 2 := by
  rcases he.cases with h|⟨p,hp,h⟩
  · exact principal_ellipse h
  · exact principal_centre h hp

theorem circular_info (hn : 2000≤P.card) (hm : 5*(3*h)≤8*P.card)
    (hc : Circular P h) :
    P.card≤2*h ∧ OnEllipse P ∧ (lines P).card=3*h ∧ ¬fits P := by
  obtain ⟨g,F,hg,hd,hs⟩ := hc
  have hh : 0<h := by
    by_contra! hb
    exact hd 1 (by decide) (by decide) (by rw [show h=0 by omega,pow_zero,one_pow])
  have hz := card_le_card hs
  rw [card_image_of_injective _ F.injective,layers_size hh (unit_ne hg) hd (by decide)] at hz
  have hi : Counts P.card (3*h) h 2 (2*h-P.card) :=
    ⟨hh,by decide,by omega,rfl,by omega⟩
  obtain ⟨hl,hf,-⟩ := jamison_layer_deletions (by omega) hi (by omega) hg hd hs
  have he : OnEllipse P :=
    ⟨F,fun x hx => layers_unit hh hg _ (hs (mem_image_of_mem F hx))⟩
  exact ⟨hz,he,hl,by unfold fits;rw [hl];exact hf⟩

theorem central_info (hn : 2000≤P.card) (hm : 5*(3*h)≤8*P.card) (hc : Central P h) :
    P.card≤2*h+1 ∧ General P ∧ (∃ x, SingleInterior P x) ∧ Chief P 2 ∧
    (lines P).card=3*h ∧ ¬OnConic P := by
  obtain ⟨ho,D,hd,he⟩ := hc
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hh := card_deletion ho hd
  rw [←hF,card_image_of_injective _ F.injective] at hh
  obtain ⟨hg,hi,hl,hq⟩ := deletion_admissible (by omega) ho hd (by omega)
  rw [←hF] at hg hi hl hq
  rw [card_lines_affine] at hl
  have hg' := hg.image_affine F.symm
  have hi' := hi.image_affine F.symm
  rw [image_affine_symm] at hg' hi'
  have hf : EllipseOrCentre P := by
    refine ⟨F,fun x hx => ?_⟩
    have h : F x ∈ deletion h D := hF ▸ mem_image_of_mem F hx
    exact (mem_insert.mp (deletion_subset _ _ h)).imp_right (rim_unit ho.pos)
  exact ⟨by omega,hg',⟨_,hi'⟩,principal hf,hl,fun H => hq (H.image_affine F)⟩

theorem obstruction (hg : General P) (hn : 2000≤P.card)
    (hm : 5*(lines P).card≤8*P.card) (hc : Chief P 2) (hf : ¬fits P) :
    ∃ h, (lines P).card=3*h ∧ (Circular P h ∨ Central P h) := by
  rcases (lifted hg hn hm hc).cases with he|⟨x,hx,he⟩
  · obtain ⟨h,hl,-,hs⟩ := of_ellipse he hn hm hf
    exact ⟨h,hl,.inl hs⟩
  obtain ⟨h,hs⟩ := centred_classification hg hx he (by unfold productThreshold;omega) hm
  obtain ⟨D,hd,-,hd'⟩ := hs.deletion
  exact ⟨h,hs.directions,.inr ⟨hs.odd,D,hd,hd'⟩⟩

end RimSpectrum

end Directions
