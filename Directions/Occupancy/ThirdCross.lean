module

public import Directions.Occupancy.ViewEnergy

/-!
# Cross directions and point sets in convex position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Third

open Views Corners

variable {P V S O : Finset ℂ} {x y z : ℂ} {b : ℕ}

theorem between (hy : Vertex V y) (hx : x ∈ V) (hz : z ∈ V) (hne : x ≠ y)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : u • x + v • z = (u+v) • y) : False := by
  have hw := add_pos hu hv
  apply hne
  apply hy.2 (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hz)
  refine ⟨u/(u+v),v/(u+v),by positivity,by positivity,by rw [←add_div,div_self hw.ne'],?_⟩
  apply smul_right_injective ℂ hw.ne'
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hw.ne',mul_div_cancel₀ _ hw.ne',he]

theorem convex_general (hv : ∀ x ∈ V, Vertex V x) : General V := by
  intro x hx y hy z hz hxy hxz hyz he
  rw [collinear_iff_code hxy hxz,
    code_eq_iff (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hxz.symm)] at he
  obtain ⟨t,ht⟩ := he
  have hn : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact hxy (sub_eq_zero.mp ht.symm).symm
  have hn' : t ≠ 1 := by
    rintro rfl
    rw [one_smul] at ht
    exact hyz (sub_left_inj.mp ht).symm
  rw [smul_sub] at ht
  rcases lt_or_gt_of_ne hn with h|h
  · apply between (hv x hx) hy hz hxy.symm zero_lt_one (neg_pos.mpr h)
    rw [one_smul,neg_smul,add_smul,one_smul,neg_smul]
    rw [sub_eq_iff_eq_add.mp ht]
    abel
  rcases lt_or_gt_of_ne hn' with h'|h'
  · apply between (hv y hy) hx hz hxy (sub_pos.mpr h') h
    rw [sub_add_cancel,one_smul,sub_smul,one_smul]
    rw [sub_eq_iff_eq_add.mp ht]
    abel
  apply between (hv z hz) hx hy hxz (sub_pos.mpr h') zero_lt_one
  rw [sub_add_cancel,one_smul,sub_smul,one_smul]
  rw [sub_eq_iff_eq_add.mp ht]
  abel

def links (V O : Finset ℂ) := (V ×ˢ O).filter fun w => w.1 ≠ w.2

def crossCodes (V O : Finset ℂ) := (links V O).image fun w => code (w.1-w.2)

theorem mem_cross {d : ℂ} :
    d ∈ crossCodes V O ↔ ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧ code (x-y) = d := by
  simp only [crossCodes,links,mem_image,mem_filter,mem_product,Prod.exists,and_assoc]
  grind

theorem card_cross (V O : Finset ℂ) :
    {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧ L = ray (x-y)}.ncard =
      (crossCodes V O).card := by
  classical
  let R := (links V O).image fun w => ray (w.1-w.2)
  have he : {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧ L = ray (x-y)} = ↑R := by
    ext L
    simp only [Set.mem_ofPred_eq,mem_coe,R,links,mem_image,mem_filter,mem_product,Prod.exists]
    grind
  rw [he,Set.ncard_coe_finset]
  exact card_image_eq_of_fibers (fun _ h _ h' => ray_eq_iff
    (sub_ne_zero.mpr (mem_filter.mp h).2) (sub_ne_zero.mpr (mem_filter.mp h').2))

theorem affine_cross (F : PlaneMap) (V O : Finset ℂ) :
    (crossCodes (V.image F) (O.image F)).card = (crossCodes V O).card := by
  have h : crossCodes (V.image F) (O.image F) =
      (links V O).image (fun w => code (F w.1-F w.2)) := by
    ext d
    rw [mem_cross,mem_image]
    constructor
    · rintro ⟨x,hx,y,hy,hne,rfl⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,ne_of_apply_ne F hne⟩,rfl⟩
    rintro ⟨⟨a,b⟩,ht,rfl⟩
    obtain ⟨hh,hne⟩ := mem_filter.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    exact ⟨_,mem_image_of_mem F ha,_,mem_image_of_mem F hb,F.injective.ne hne,rfl⟩
  rw [h]
  exact card_image_eq_of_fibers (fun _ h _ h' =>
    code_affine_iff F (mem_filter.mp h).2 (mem_filter.mp h').2)

theorem board (g : Polygon S) (hs : S ⊆ V) (hi : Set.InjOn re ↑(V ∪ O)) :
    Nonempty (Board S O ((crossCodes V O).image chart)) := by
  refine ⟨⟨g,?_,?_⟩⟩
  · intro p i hp hi hn
    exact mem_image_of_mem chart (mem_cross.mpr ⟨_,hs (g.mem _ hi),_,hp,hn.symm,rfl⟩)
  intro p i hp hj hn he
  exact hn (hi (mem_union_right _ hp) (mem_union_left _ (hs (g.mem _ hj))) he)

theorem cross_mono (hs : O ⊆ P) : crossCodes V O ⊆ crossCodes V P := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_cross.mp hd
  exact mem_cross.mpr ⟨_,hx,_,hs hy,hne,rfl⟩

theorem cross_le (hs : V ⊆ P) (ho : O ⊆ P) : (crossCodes V O).card ≤ (lines P).card := by
  rw [card_lines]
  apply card_le_card
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_cross.mp hd
  exact code_sub_mem (hs hx) (ho hy) hne

end Third

end Directions
