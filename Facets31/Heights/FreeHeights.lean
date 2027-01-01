/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeParallelCost

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres
variable {T : Finset Point} {p z w : Point} {A W : Finset ℂ}
variable {d r k n b s : ℕ} {S : Finset Chart} {a : ℝ}

def heights (T : Finset Point) := T.image Prod.snd

theorem level_axes (h : Base T p z) (hh : (heights T).card≤d+1) :
    ∃ Q : Fin d → ℂˣ, Wulff.Allowed (family T p z) Q := by
  let H := (heights T).erase p.2
  have he : H.card≤d := by
    have hm : p.2∈heights T := mem_image_of_mem _ h.first
    rw [show H=(heights T).erase p.2 from rfl,card_erase_of_mem hm]
    omega
  have hn : ∀ a∈H, a≠0 := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_erase.mp ha).2
    exact h.ext w hw
  let f : H ↪ Fin d := (equivFinOfCardEq (rfl : H.card=H.card)).toEmbedding.trans
    (Fin.castLEEmb he)
  let g := fun a : H => Units.mk0 (p.2/a.val) (div_ne_zero (h.ext _ h.first) (hn _ a.property))
  let Q := Function.extend f g (fun _ => 1)
  refine ⟨Q,?_⟩
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  by_cases hx : w.2=p.2
  · exact Or.inl ((div_eq_one_iff_eq (h.ext _ hw)).mpr hx.symm)
  let y : H := ⟨w.2,mem_erase.mpr ⟨hx,mem_image_of_mem _ hw⟩⟩
  exact Or.inr ⟨f y,by unfold Q;rw [f.injective.extend_apply];rfl⟩

theorem parallel_price (hp : p.2≠0) (he : ∀ z∈T,z.2≠0) (A : Finset ℂ) :
    excess A T ≤ (ComplexGap.Two.joint (T.image (chart p)) A).card + T.card^2 := by
  have hv : (directions (scene A T)).card ≤
      (Inactive.images A T p).card + T.card^2 + 1 := by
    apply (card_le_card (Inactive.cover A hp he)).trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (Inactive.internal T))) _
  have hm := card_sdiff_add_card_inter (Inactive.images A T p) A
  have hu : (Inactive.images A T p ∩ A).card ≤ A.card := card_le_card inter_subset_right
  change _ ≤ (Inactive.images A T p \ A).card + T.card^2
  unfold excess
  omega

theorem crude_chart (T : Finset Point) (p : Point) (A : Finset ℂ) :
    (ComplexGap.Two.joint (T.image (chart p)) A).card ≤ T.card*A.card := by
  apply (card_le_card sdiff_subset).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum fun g _ => card_image_le).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ card_image_le


end Free

end Levels

end ComplexGap

end Directions.Critical
