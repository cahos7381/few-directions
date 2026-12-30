module

public import Lift30.Background.Rigidity.PrismRatio

/-!
# Every absent label gives a perfect choice on the two-element reflection orbits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

namespace Border
variable (e : Border S N)
include e

theorem cover (ha : a∈absent S N) : S ∪ S.image (a/·)=roots N := by
  obtain ⟨x,hx,hx'⟩ := e.owner ha
  have hv := (mem_sdiff.mp ha).1
  have hn := unit_ne (roots_unit e.pos hv)
  let T := S.image (a/·)
  have hi : S∩T⊆{x,-x} := by
    intro z hz
    obtain ⟨hz,ht⟩ := mem_inter.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp ht
    have hw := (div_eq_iff (unit_ne (e.unit _ hy))).mp he
    have hh := e.equal hz hy (hw ▸ ha)
    rw [mem_insert,mem_singleton,←sq_eq_sq_iff_eq_or_eq_neg,sq,sq,hx',hw,←hh]
  have hT : T.card=S.card := card_image_of_injective _ (fun y z he =>
    inv_injective (mul_left_cancel₀ hn (by simpa only [div_eq_mul_inv] using he)))
  have ht : T⊆roots N := image_subset_iff.mpr fun _ hy => div_root e.pos hv (e.sub hy)
  refine eq_of_subset_of_card_le (union_subset e.sub ht) ?_
  rw [card_roots e.pos]
  change N≤(S∪T).card
  have := (card_le_card hi).trans card_le_two
  have := card_inter_add_card_union S T
  have := e.size
  omega

theorem flip (ha : a∈absent S N) (hx : x∈roots N) (ht : x∉S) : a/x∈S := by
  obtain ⟨y,hy,he⟩ := mem_image.mp ((mem_union.mp ((e.cover ha).symm.subset hx)).resolve_left ht)
  rw [←he,div_div_cancel₀ (unit_ne (roots_unit e.pos (mem_sdiff.mp ha).1))]
  exact hy

theorem fixed (ha : a∈absent S N) (hx : x∈roots N) (he : x*x=a) : x∈S := by
  by_contra h
  have hv := e.flip ha hx h
  rw [←he,mul_div_cancel_right₀ _ (unit_ne (roots_unit e.pos hx))] at hv
  exact h hv

theorem toggle (ha : a∈absent S N) (hx : x∈roots N) (hn : x*x≠a) :
    a/x∈S ↔ x∉S := by
  refine ⟨fun h h' => ?_,e.flip ha hx⟩
  have ht := div_mul_cancel₀ a (unit_ne (roots_unit e.pos hx))
  have he := e.equal h h' (ht.symm ▸ ha)
  exact hn (by rwa [he] at ht)

theorem partner (hx : x∈roots N) : -x∈roots N := by
  rw [mem_roots e.pos,e.even.neg_pow]
  exact (mem_roots e.pos).mp hx

end Border

end Turn.Rim

end Directions
