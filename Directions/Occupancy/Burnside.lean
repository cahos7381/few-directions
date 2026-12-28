module

public import Directions.Occupancy.Shapes

/-!
# The counting identity for affine equivalence classes

Double count pairs of a deletion and a motion fixing it. For each affine
class the stabilizer sizes sum to 2h, by translating a transporter coset.
This is the orbit-counting lemma applied directly to our affine classes.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Symmetry

variable {h t : ℕ} {D E : Finset ℂ} {F G : PlaneMap}

def transport (h : ℕ) (D E : Finset ℂ) : Finset PlaneMap :=
  (motions h).filter fun F => D.image F = E

def fixedSets (h t : ℕ) (F : PlaneMap) : Finset (Finset ℂ) :=
  (powersetCard t (rim h)).filter fun D => D.image F = D

theorem transport_card (hh : 3 ≤ h) (ho : Odd h)
    (hf : F ∈ motions h) (he : D.image F = E) :
    (transport h E E).card = (transport h D E).card := by
  subst E
  have hfs := symm_mem hh ho hf
  refine card_bij' (fun G _ => F.trans G) (fun H _ => F.symm.trans H) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hg, he⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨trans_mem hh ho hf hg, ?_⟩
    rw [image_image] at he
    exact he
  · intro H hh'
    obtain ⟨hm, he⟩ := mem_filter.mp hh'
    refine mem_filter.mpr ⟨trans_mem hh ho hfs hm, ?_⟩
    change (D.image F).image (H ∘ F.symm) = _
    rw [← image_image, image_affine_symm, he]
  · intro G _
    ext x
    simp
  · intro G _
    ext x
    simp

open scoped Classical in
def fiber (h t : ℕ) (D : Finset ℂ) : Finset (Finset ℂ) :=
  (powersetCard t (rim h)).filter fun E => shapeOf h E = shapeOf h D

theorem fiber_total (hh : 3 ≤ h) (ho : Odd h) (ht : 2 * t < h)
    (hd : D ∈ powersetCard t (rim h)) :
    ∑ E ∈ fiber h t D, (transport h E E).card = 2 * h := by
  classical
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hd
  have ha (F : PlaneMap) (hf : F ∈ motions h) : D.image F ∈ fiber h t D := by
    have he : D.image F ⊆ rim h := (image_mono _ hs).trans (motion_rim ho.pos hf).subset
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he, (card_image_of_injective _ F.injective).trans hc⟩,
      ((shape_eq_iff hh ho hs he (by omega)).mpr ⟨F, hf, rfl⟩).symm⟩
  calc
    _ = ∑ E ∈ fiber h t D, (transport h D E).card := by
      refine sum_congr rfl fun E he => ?_
      obtain ⟨he, heq⟩ := mem_filter.mp he
      have hs' := (mem_powersetCard.mp he).1
      obtain ⟨F, hf, hf'⟩ := (shape_eq_iff hh ho hs hs' (by omega)).mp heq.symm
      exact transport_card hh ho hf hf'
    _ = 2 * h := by
      have hi := sum_fiberwise_of_maps_to (g := fun F : PlaneMap => D.image F) ha
        (fun _ => (1 : ℕ))
      simpa [transport, card_motions ho] using hi

open scoped Classical in
theorem burnside (hh : 3 ≤ h) (ho : Odd h) (ht : 2 * t < h) :
    ((powersetCard t (rim h)).image (shapeOf h)).card * (2 * h) =
    ∑ F ∈ motions h, (fixedSets h t F).card := by
  classical
  let B := powersetCard t (rim h)
  let X := B.image (shapeOf h)
  have ha : ∀ D ∈ B, shapeOf h D ∈ X := fun _ hd => mem_image_of_mem _ hd
  have he := sum_fiberwise_of_maps_to (g := shapeOf h) ha
    (fun D => (transport h D D).card)
  have hs : ∑ D ∈ B, (transport h D D).card = X.card * (2 * h) := by
    rw [← he]
    apply sum_const_nat
    intro C hc
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hc
    exact fiber_total hh ho ht hd
  change X.card * (2 * h) = _
  rw [← hs]
  simp only [B, transport, fixedSets, card_filter]
  apply sum_comm

end Symmetry
end Directions
