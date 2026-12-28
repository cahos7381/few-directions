module

public import Directions.Conic.PencilSwap

/-!
# A positive fifth power of shared motions at almost every ordered pair
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring Wiring.Sectors
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i j H d A N Q : ℕ}
  {E : Finset (ℂ × ℂ)} {t r : ℂ × ℂ}

def sparse (P : Finset ℂ) (H : ℕ) :=
  P.offDiag.filter fun t => (images P H t.1 t.2).card < H

theorem sparse_le (hp : Regular P) :
    (sparse P H).card ≤ 2*(slim P H).card := by
  have hs : sparse P H ⊆ slim P H ∪ (slim P H).image Prod.swap := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_filter.mp ht
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp h
    rcases lt_or_gt_of_ne (hp.re_ne ha hb hab) with hlt | hgt
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨ha,hb⟩,hlt⟩,hc⟩))
    have hh := lt_of_le_of_lt (images_le_swap hp.gen hb ha hab.symm) hc
    exact mem_union.mpr (.inr (mem_image.mpr ⟨t.swap,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hb,ha⟩,hgt⟩,hh⟩,rfl⟩))
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))

theorem sparse_push (P : Finset ℂ) (H : ℕ) (F : PlaneMap) :
    (sparse P H).card ≤ (sparse (P.image F) H).card := by
  apply card_le_card_of_injOn (Prod.map F F) _ (F.injective.prodMap F.injective).injOn
  intro t ht
  obtain ⟨h,he⟩ := mem_filter.mp ht
  obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp h
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem F ha,mem_image_of_mem F hb,
    F.injective.ne hab⟩,(images_affine F P H _ _).trans_lt he⟩

theorem pull_chief (F : PlaneMap) (hc : Chief (P.image F) d) : Chief P d := by
  obtain ⟨A,ha,he,hl,hu⟩ := hc
  refine ⟨A.image F.symm,?_,he.image_affine _,?_,?_⟩
  · simpa only [image_affine_symm] using (image_subset_image (f:=F.symm) ha)
  · rw [card_image_of_injective _ F.injective] at hl
    rwa [card_image_of_injective _ F.symm.injective]
  intro B hb hq hs
  have hw := hu (B.image F) (image_subset_image hb) (hq.image_affine F)
    (by rwa [card_image_of_injective _ F.injective])
  simpa only [image_affine_symm] using (image_subset_image (f:=F.symm) hw)

theorem abundant (hd : 2≤d) (hq : 0<Q) :
    ∃ C N : ℕ, 0<C ∧ ∀ (P : Finset ℂ), General P → N≤P.card →
      (lines P).card≤d*P.card → ¬Chief P d → ∀ H : ℕ, C*H^5≤P.card →
        Q*(sparse P H).card < P.card^2 := by
  obtain ⟨C,N,hc,hu⟩ := many_motions hd (show 0<2*Q by omega)
  refine ⟨C,N,hc,?_⟩
  intro P hg hn hm he H hh
  obtain ⟨F,h⟩ := shear_separates P
  have hp : Regular (P.image F) := ⟨hg.image_affine F,h⟩
  have hn' := card_image_of_injective P F.injective
  have hi := hu _ hp (by rwa [hn']) (by rwa [card_lines_affine,hn'])
    (fun hx => he (pull_chief F hx)) H (by rwa [hn'])
  rw [hn'] at hi
  refine lt_of_le_of_lt (Nat.mul_le_mul_left Q ((sparse_push P H F).trans (sparse_le hp))) ?_
  rwa [←mul_assoc,mul_comm Q 2]

end Directions.ViewPencils
