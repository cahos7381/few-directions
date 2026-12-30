module

public import Lift30.Background.Groups.CyclicAuditMove
public import Lift30.Background.Groups.CyclicAuditSafe

/-!
# Geometric realization and normalization of indices in a polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}

theorem label_count (hp : 0<N) (hg : IsPrimitiveRoot g N) (hA : A⊆range N) :
    (lines (A.image (g^·))).card=(labels N A).card := by
  have hl : ∀ i∈A, i<N := fun _ hi => mem_range.mp (hA hi)
  rw [card_lines,←prod_card,lift hp hg hl]
  have he : (sums A).image (g^·)=(labels N A).image (g^·) := by
    rw [labels,image_image]
    apply image_congr
    intro i _
    simp only [Function.comp_apply,hg.eq_orderOf,pow_mod_orderOf]
  have hm : ∀ i∈labels N A, i<N := by
    intro i hi
    obtain ⟨j,-,rfl⟩ := mem_image.mp hi
    exact Nat.mod_lt _ hp
  rw [he]
  exact card_image_of_injOn (fun _ hi _ hj => hg.pow_inj (hm _ hi) (hm _ hj))

theorem rotated (hg : IsPrimitiveRoot g N) (hj : j<N) (A : Finset ℕ) :
    shift (g^j) ((A.image (back N j)).image (g^·))=A.image (g^·) := by
  rw [shift,image_image,image_image]
  apply image_congr
  intro i _
  simp only [Function.comp_apply,←pow_add,back]
  split
  · rw [show j+(i+N-j)=i+N by omega,pow_add,hg.pow_eq_one,mul_one]
  rw [show j+(i-j)=i by omega]

theorem rebased (hp : 0<N) (hA : A⊆range N) (hj : j<N) :
    (labels N (A.image (back N j))).card=(labels N A).card := by
  have hg := Complex.isPrimitiveRoot_exp N hp.ne'
  have hs : A.image (back N j)⊆range N := image_subset_iff.mpr (fun _ hi =>
    mem_range.mpr (back_lt (mem_range.mp (hA hi)) hj))
  rw [←label_count hp hg hs,←label_count hp hg hA,←rotated hg hj A,shift_lines
    (pow_ne_zero _ (hg.ne_zero hp.ne'))]

theorem normalized (hp : 0<N) (hA : A⊆range N) :
    ∃ C⊆range N, C.card=A.card ∧ (labels N C).card=(labels N A).card ∧ Balanced N C := by
  let candidates := (powersetCard A.card (range N)).filter fun C =>
    (labels N C).card=(labels N A).card
  have ha : A∈candidates := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hA,rfl⟩,rfl⟩
  obtain ⟨C,hc,hm⟩ := candidates.exists_min_image (fun X => ∑ i∈X, i) ⟨A,ha⟩
  obtain ⟨hv,hl⟩ := mem_filter.mp hc
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hv
  refine ⟨C,hs,he,hl,moment_min hs ?_⟩
  intro j hj
  have h := mem_range.mp (hs hj)
  apply hm
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,(rebased hp hs h).trans hl⟩
  · exact image_subset_iff.mpr (fun _ hv => mem_range.mpr (back_lt (mem_range.mp (hs hv)) h))
  rw [card_image_of_injOn (back_inj hs h),he]

theorem certify (hp : 0<N) (hf : FitsOrder P N) :
    test N P.card (lines P).card=true := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨g,hg⟩ : ∃ g : ℂ, IsPrimitiveRoot g N := ⟨_,Complex.isPrimitiveRoot_exp N hp.ne'⟩
  have hi : ∀ i∈range N, i<N := fun _ => mem_range.mp
  have he : (range N).image (g^·)=roots N := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun i _ => power_root hp hg.pow_eq_one i)
    rw [card_image_of_injOn (fun _ ha _ hb => hg.pow_inj (hi _ ha) (hi _ hb)),
      card_range,card_roots hp]
  rw [←he] at hF
  obtain ⟨A,hA,ha⟩ := subset_image_iff.mp hF
  obtain ⟨C,hC,hc,hl,hb⟩ := normalized hp hA
  have hw : A.card=P.card := by
    have h := congrArg Finset.card ha
    rwa [card_image_of_injOn (fun _ hx _ hy => hg.pow_inj (hi _ (hA hx)) (hi _ (hA hy))),
      card_image_of_injective _ F.injective] at h
  have hh := admissible hC hb
  rw [hc,hw,hl,←label_count hp hg hA,ha,card_lines,card_codes_affine,←card_lines] at hh
  exact hh

end Turn.Mask

end Directions
