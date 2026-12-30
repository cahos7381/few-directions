module

public import Addenda.Configurations.SpanClassDihedral

/-!
# Five points determine one affine chart for every regular polygon containing them
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


/-- The actual vertex set in the original plane, with a prescribed positive order. -/
def WholePolygon (A : Finset ℂ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ G : PlaneMap, A.image G = roots m

theorem whole_card (ha : WholePolygon A m) : A.card = m := by
  obtain ⟨hm,G,hG⟩ := ha
  rw [← card_image_of_injective _ G.injective,hG,card_roots hm]

theorem whole_fits (ha : WholePolygon A m) (h : P ⊆ A) : FitsOrder P m := by
  obtain ⟨_,G,hG⟩ := ha
  exact ⟨G,(image_mono G h).trans_eq hG⟩

theorem polygon_frame (hp : 5 ≤ P.card) (he : OnEllipse P) :
    ∃ F : PlaneMap, UnitSet (P.image F) ∧ 1 ∈ P.image F := by
  obtain ⟨F,X,heq,hu,h₁⟩ := as_circle he (by omega)
  refine ⟨F,?_,?_⟩ <;> rw [heq]
  · exact hu
  exact mem_coords.mpr h₁

theorem whole_frame (hp : 5 ≤ P.card) (hu : UnitSet (P.image F)) (h₁ : 1 ∈ P.image F)
    (ha : WholePolygon A m) (hs : P ⊆ A) :
    A.image F = roots m := by
  have hc := whole_card ha
  have hf := whole_fits ha hs
  obtain ⟨hm,G,hG⟩ := ha
  have ht (S : Finset ℂ) : (S.image G).image (G.symm.trans F) = S.image F := by
    simp only [image_image,Function.comp_def,AffineEquiv.trans_apply,AffineEquiv.symm_apply_apply]
  have hs' : P.image G ⊆ roots m := (image_mono G hs).trans_eq hG
  have hv : (P.image G).image (G.symm.trans F) ⊆ roots m := by
    rw [ht]
    exact hf.normal hm hp hu h₁
  have hi := isometry_of_image (by rwa [card_image_of_injective _ G.injective]) hm hs' hv
  apply eq_of_subset_of_card_le
  · rw [← ht]
    exact isometry_acts hm hi hG.subset
  rw [card_roots hm,card_image_of_injective _ F.injective,hc]

end BandGap

end Directions
