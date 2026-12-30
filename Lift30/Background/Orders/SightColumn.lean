module

public import Lift30.Background.Orders.SightClass

/-!
# A coordinate-free column bound for individual directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

open Wiring

def serves (P : Finset ℂ) (z : ℂ) := (P.erase z).image (fan z)

theorem spread (hg : General P) (hd : d∈codes P) :
    (P.filter (fun z => d∉serves P z)).card ≤ 2*slack P := by
  obtain ⟨F,hF⟩ := shear_separates P
  let B := P.image F
  have hb : Regular B := ⟨hg.image_affine F,hF⟩
  have hn : B.card = P.card := card_image_of_injective _ F.injective
  have he := Turn.slope_count hb
  have hi : Set.InjOn chart ↑(codes B) :=
    card_image_iff.mp (he.trans (card_lines B))
  have hc : deficit B = slack P := by
    rw [deficit,he,hn,slack,show B=P.image F from rfl,card_lines_affine]
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
  let u := Directions.code (F x-F y)
  have hu : u∈codes B :=
    code_sub_mem (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (F.injective.ne hxy)
  have ht := Jet.column hb (show chart u ∈ slopeSet B from mem_image_of_mem _ hu)
  rw [hc] at ht
  rw [←card_image_of_injective _ F.injective]
  apply le_trans _ ht
  apply card_le_card
  refine image_subset_iff.mpr fun z hz => ?_
  obtain ⟨hz,hno⟩ := mem_filter.mp hz
  have hz' : F z∈B := mem_image_of_mem _ hz
  refine mem_filter.mpr ⟨hz',mem_sdiff.mpr ⟨mem_image_of_mem _ hu,?_⟩⟩
  intro h
  obtain ⟨p,hp,h⟩ := mem_image.mp h
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have hqz : q≠z := ne_of_apply_ne _ hne
  have ha : Directions.code (F q-F z)=u :=
    hi (code_sub_mem (mem_image_of_mem _ hq) hz' hne) hu h
  exact hno (mem_image.mpr ⟨q,mem_erase.mpr ⟨hqz,hq⟩,(code_affine_iff F hqz hxy).mp ha⟩)

theorem served (hg : General P) (hd : d∈codes P) :
    P.card-2*slack P ≤ (P.filter (fun z => d∈serves P z)).card := by
  have h := spread hg hd
  have := card_filter_add_card_filter_not (s:=P) (fun z => d∈serves P z)
  omega

end Sight

end Directions
