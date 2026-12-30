module

public import Addenda.Limits.BandGapPolygonRoot

/-!
# Intersection, containment and uniqueness of affine regular vertex sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


theorem whole_joint_frame (ha : WholePolygon A m) (hb : WholePolygon B n)
    (hp : 5 ≤ (A ∩ B).card) :
    ∃ F : PlaneMap, A.image F = roots m ∧ B.image F = roots n := by
  obtain ⟨F,hu,h₁⟩ := polygon_frame hp ((whole_fits ha inter_subset_left).ellipse ha.1)
  exact ⟨F,whole_frame hp hu h₁ ha inter_subset_left,whole_frame hp hu h₁ hb inter_subset_right⟩

theorem whole_meet (ha : WholePolygon A m) (hb : WholePolygon B n)
    (hp : 5 ≤ (A ∩ B).card) : WholePolygon (A ∩ B) (m.gcd n) := by
  obtain ⟨F,h₁,h₂⟩ := whole_joint_frame ha hb hp
  exact ⟨Nat.gcd_pos_of_pos_left _ ha.1,F,by
    rw [image_inter _ _ F.injective,h₁,h₂,root_order_meet ha.1 hb.1]⟩

theorem whole_meet_card (ha : WholePolygon A m) (hb : WholePolygon B n) :
    (A ∩ B).card ≤ 4 ∨ (A ∩ B).card = m.gcd n := by
  by_cases hp : 5 ≤ (A ∩ B).card
  · exact Or.inr (whole_card (whole_meet ha hb hp))
  exact Or.inl (by omega)

theorem whole_containment (ha : WholePolygon A m) (hb : WholePolygon B n)
    (hp : 5 ≤ (A ∩ B).card) : A ⊆ B ↔ m ∣ n := by
  obtain ⟨F,h₁,h₂⟩ := whole_joint_frame ha hb hp
  rw [← image_subset_image_iff F.injective,h₁,h₂,root_order_subset ha.1 hb.1]

theorem whole_unique (hp : 5 ≤ P.card) (ha : WholePolygon A m) (hb : WholePolygon B m)
    (hs : P ⊆ A) (ht : P ⊆ B) : A = B := by
  obtain ⟨F,h₁,h₂⟩ := whole_joint_frame ha hb
    (hp.trans (card_le_card (subset_inter hs ht)))
  exact image_injective F.injective (h₁.trans h₂.symm)

end BandGap

end Directions
