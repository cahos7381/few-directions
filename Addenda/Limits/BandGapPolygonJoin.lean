module

public import Addenda.Limits.BandGapPolygonMeet

/-!
# Least common containing polygon and divisibility of every admissible order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


theorem whole_extension_iff (hp : 5 ≤ P.card) (hm : 0 < m) :
    (∃! A : Finset ℂ, WholePolygon A m ∧ P ⊆ A) ↔ FitsOrder P m := by
  constructor
  · rintro ⟨A,⟨ha,hs⟩,_⟩
    exact whole_fits ha hs
  rintro ⟨F,hF⟩
  have he : ((roots m).image F.symm).image F = roots m := image_affine_symm F.symm _
  have ha : WholePolygon ((roots m).image F.symm) m := ⟨hm,F,he⟩
  have hs : P ⊆ (roots m).image F.symm := by
    rw [← image_subset_image_iff F.injective,he]
    exact hF
  exact ⟨_,⟨ha,hs⟩,fun B hb => whole_unique hp hb.1 ha hb.2 hs⟩

theorem whole_divides (ha : WholePolygon A m) (hp : 5 ≤ A.card) (hk : 0 < k)
    (hf : FitsOrder A k) : m ∣ k := by
  obtain ⟨B,⟨hb,hs⟩,_⟩ := (whole_extension_iff hp hk).mpr hf
  exact (whole_containment ha hb (hp.trans (card_le_card (subset_inter (Subset.refl A) hs)))).mp hs

theorem whole_join_order (ha : WholePolygon A m) (hb : WholePolygon B n)
    (hp : 5 ≤ (A ∩ B).card) : ExactOrder (A ∪ B) (m.lcm n) := by
  obtain ⟨F,h₁,h₂⟩ := whole_joint_frame ha hb hp
  refine ⟨Nat.lcm_pos ha.1 hb.1,fun k hk => ⟨?_,fun hd => ⟨F,?_⟩⟩⟩
  · rintro ⟨G,hG⟩
    rw [image_union,union_subset_iff] at hG
    exact Nat.lcm_dvd (whole_divides ha (hp.trans (card_le_card inter_subset_left)) hk ⟨G,hG.1⟩)
      (whole_divides hb (hp.trans (card_le_card inter_subset_right)) hk ⟨G,hG.2⟩)
  rw [image_union,h₁,h₂,root_order_join ha.1 hb.1 hk]
  exact hd

theorem whole_join (ha : WholePolygon A m) (hb : WholePolygon B n)
    (hp : 5 ≤ (A ∩ B).card) :
    ∃! U : Finset ℂ, WholePolygon U (m.lcm n) ∧ A ∪ B ⊆ U ∧
      ∀ S k, WholePolygon S k → A ∪ B ⊆ S → U ⊆ S := by
  have h₅ := hp.trans (card_le_card ((inter_subset_left (s₁ := A) (s₂ := B)).trans
    (subset_union_left (s₂ := B))))
  have ho := whole_join_order ha hb hp
  obtain ⟨U,⟨hu,hs⟩,hq⟩ := (whole_extension_iff h₅ ho.1).mpr ho.fits
  refine ⟨U,⟨hu,hs,?_⟩,fun V hv => hq V ⟨hv.1,hv.2.1⟩⟩
  intro S k hS ht
  exact (whole_containment hu hS (h₅.trans (card_le_card (subset_inter hs ht)))).mpr
    ((ho.2 _ hS.1).mp (whole_fits hS ht))

end BandGap

end Directions
