module

public import Directions.Occupancy.Symmetries

/-!
# Counting actual affine equivalence classes

An affine class is the set of all images under invertible real affine maps.
A deletion set is a subset of the 2h rim vertices, never including the origin.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

def affineClass (P : Finset ℂ) : Set (Finset ℂ) :=
  {Q | ∃ F : PlaneMap, P.image F = Q}

/-- All affine classes of n-point configurations with one interior point and m directions. -/
def shapes (n m : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ (P : Finset ℂ) (p : ℂ), P.card = n ∧ General P ∧ SingleInterior P p ∧
    (lines P).card = m ∧ affineClass P = C}

def deletion (h : ℕ) (D : Finset ℂ) := model h \ D

def shapeOf (h : ℕ) (D : Finset ℂ) := affineClass (deletion h D)

variable {P Q D E : Finset ℂ} {n m h t : ℕ} {F : PlaneMap}

theorem affineClass_image (F : PlaneMap) (P : Finset ℂ) :
    affineClass (P.image F) = affineClass P := by
  ext Q
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨F.trans G, by rw [image_image]; rfl⟩
  · rintro ⟨G, rfl⟩
    refine ⟨F.symm.trans G, ?_⟩
    change (P.image F).image (G ∘ F.symm) = _
    rw [← image_image, image_affine_symm]

theorem affineClass_eq_iff : affineClass P = affineClass Q ↔ ∃ F : PlaneMap, P.image F = Q := by
  constructor
  · intro he
    have hm : Q ∈ affineClass Q := ⟨AffineEquiv.refl _ _, by change Q.image id = Q; rw [image_id]⟩
    exact (show Q ∈ affineClass P by rwa [he])
  · rintro ⟨F, rfl⟩
    exact (affineClass_image F P).symm

theorem zero_mem_deletion (ho : Odd h) (hs : D ⊆ rim h) : 0 ∈ deletion h D :=
  mem_sdiff.mpr ⟨mem_insert_self .., fun h => zero_notMem_rim ho.pos (hs h)⟩

theorem deletion_subset (h : ℕ) (D : Finset ℂ) : deletion h D ⊆ model h := sdiff_subset

theorem recover_deletion (hs : D ⊆ rim h) : rim h \ deletion h D = D := by
  ext x
  have h := @hs x
  simp only [deletion, model, mem_sdiff, mem_insert]
  tauto

theorem card_deletion (ho : Odd h) (hs : D ⊆ rim h) :
    D.card + (deletion h D).card = 2 * h + 1 := by
  have he := deletion_count ho (zero_mem_deletion ho hs) (deletion_subset h D)
  rwa [recover_deletion hs] at he

theorem deletion_admissible (hh : 3 ≤ h) (ho : Odd h) (hs : D ⊆ rim h)
    (ht : 2 * D.card < h) : General (deletion h D) ∧ SingleInterior (deletion h D) 0 ∧
      (lines (deletion h D)).card = 3 * h ∧ ¬OnConic (deletion h D) := by
  apply arbitrary_deletions hh ho (zero_mem_deletion ho hs) (deletion_subset h D)
  rwa [recover_deletion hs]

namespace Symmetry

theorem image_deletion (h0 : 0 < h) (hm : F ∈ motions h) (D : Finset ℂ) :
    (deletion h D).image F = deletion h (D.image F) := by
  rw [deletion, image_sdiff _ _ F.injective, motion_model h0 hm, deletion]

theorem image_deletion_rigid (hh : 3 ≤ h) (ho : Odd h)
    (hd : D ⊆ rim h) (he : E ⊆ rim h) (ht : 2 * D.card < h)
    (hf : (deletion h D).image F = deletion h E) :
    F ∈ motions h ∧ D.image F = E := by
  have hc := card_deletion ho hd
  have hc' := card_deletion ho he
  have hcard := card_image_of_injective (deletion h D) F.injective
  rw [hf] at hcard
  have hi := (deletion_admissible hh ho hd ht).2.1
  have hi' := (deletion_admissible hh ho he (by omega)).2.1
  have h0 : F 0 = 0 := by
    by_contra hn
    apply hi.not_vertex
    rw [← vertex_iff F, hf]
    exact hi'.vertex (by rw [← hf]; exact mem_image_of_mem _ hi.1) hn
  let S := (deletion h D).erase 0
  have hS : S.card = (deletion h D).card - 1 := card_erase_of_mem hi.1
  have hs : S ⊆ rim h := fun x hx =>
    (mem_insert.mp (deletion_subset h D (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have ha : S.image F ⊆ rim h := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hb : F y ∈ deletion h E := by
      rw [← hf]
      exact mem_image_of_mem _ (mem_erase.mp hy).2
    exact (mem_insert.mp (deletion_subset _ _ hb)).resolve_left
      (fun h => (mem_erase.mp hy).1 (F.injective (h.trans h0.symm)))
  have hm := dense_rigidity ho (by omega) (by omega) hs h0 ha
  have hs' : D.image F ⊆ rim h := (image_mono _ hd).trans (motion_rim ho.pos hm).subset
  rw [image_deletion ho.pos hm] at hf
  exact ⟨hm, by rw [← recover_deletion hs', hf, recover_deletion he]⟩

/-- Two admissible deletion sets yield the same affine class exactly when a motion
of the full configuration takes one to the other. -/
theorem shape_eq_iff (hh : 3 ≤ h) (ho : Odd h)
    (hd : D ⊆ rim h) (he : E ⊆ rim h) (ht : 2 * D.card < h) :
    shapeOf h D = shapeOf h E ↔ ∃ F ∈ motions h, D.image F = E := by
  rw [shapeOf, shapeOf, affineClass_eq_iff]
  constructor
  · rintro ⟨F, hf⟩
    exact ⟨F, image_deletion_rigid hh ho hd he ht hf⟩
  · rintro ⟨F, hm, rfl⟩
    exact ⟨F, image_deletion ho.pos hm _⟩

end Symmetry

open scoped Classical in
theorem shapes_eq (hn : threshold ≤ n) (ho : Odd h) (hm : 4 * (3 * h) < 7 * (n-1))
    (ht : t + n = 2 * h + 1) :
    shapes n (3 * h) = ↑((powersetCard t (rim h)).image (shapeOf h)) := by
  classical
  have := threshold_ge
  ext C
  constructor
  · rintro ⟨P, p, rfl, hg, hi, hl, rfl⟩
    obtain ⟨k, he⟩ := classification hn hg hi (by omega)
    have hhk : k = h := by have := he.directions; omega
    subst k
    obtain ⟨F, hf, hs⟩ := he.embedding
    have hp : 0 ∈ P.image F := hf ▸ mem_image_of_mem F hi.1
    let D := model h \ P.image F
    have hd : D ⊆ rim h := fun x hx => (mem_insert.mp (mem_sdiff.mp hx).1).resolve_left
      (by rintro rfl; exact (mem_sdiff.mp hx).2 hp)
    have heq : deletion h D = P.image F := Finset.sdiff_sdiff_eq_self hs
    have hcard := card_deletion ho hd
    rw [heq, card_image_of_injective _ F.injective] at hcard
    exact mem_image.mpr ⟨D, mem_powersetCard.mpr ⟨hd, by omega⟩, by
      rw [shapeOf, heq, affineClass_image]⟩
  · intro hc
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hc
    obtain ⟨hs, hd⟩ := mem_powersetCard.mp hd
    obtain ⟨hg, hi, hl, _⟩ := deletion_admissible (by omega) ho hs (by omega)
    have he := card_deletion ho hs
    exact ⟨_, 0, by omega, hg, hi, hl, rfl⟩

end Directions
