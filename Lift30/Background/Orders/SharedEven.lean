module

public import Lift30.Background.Orders.SharedRealize
public import Lift30.Background.Structure.StableCuts

/-!
# Symmetric selections from two even polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

variable {T S : Finset ℂ} {r : ℝ} {t k : ℕ}

variable {J R W : Finset ℂ} {a g : ℕ}

theorem symm_selection (hs : SymmetricAtZero S) (hz : 0 ∉ S) (he : Even k) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ SymmetricAtZero T := by
  obtain ⟨m,h⟩ := he
  obtain ⟨I,hi,ht,hc⟩ := free_selection hz (show 2*m ≤ S.card by omega)
  have hd : Disjoint I (negs I) := disjoint_left.mpr (fun _ hx hy => ht _ hx (mem_negs.mp hy))
  refine ⟨both I,union_subset hi (image_subset_iff.mpr (fun x hx => hs x (hi hx))),?_,
    fun x hx => (symmetric I x).mpr hx⟩
  rw [both,card_union_of_disjoint hd,negs_size,hc,h]

theorem anti_sdiff (hs : SymmetricAtZero S) (ht : SymmetricAtZero T) :
    SymmetricAtZero (S \ T) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hs x h₁,fun ht' => h₂ (by simpa only [neg_neg] using ht _ ht')⟩

theorem paired_holes (hs : SymmetricAtZero S) (hz : 0 ∉ S) (he : Even g)
    (hl : 2*g ≤ S.card) :
    ∃ A B, A ⊆ S ∧ B ⊆ S ∧ A.card+g = S.card ∧ B.card+g = S.card ∧ A ∪ B = S ∧
      SymmetricAtZero A ∧ SymmetricAtZero B := by
  obtain ⟨U,hu,h₁,h₂⟩ := symm_selection hs hz he (by omega)
  have h₃ := card_sdiff_add_card_eq_card hu
  obtain ⟨W,hw,h₄,h₅⟩ := symm_selection (anti_sdiff hs h₂)
    (fun h => hz (mem_sdiff.mp h).1) he (by omega)
  have h₆ := card_sdiff_add_card_eq_card (hw.trans sdiff_subset)
  refine ⟨S \ U,S \ W,sdiff_subset,sdiff_subset,by omega,by omega,?_,
    anti_sdiff hs h₂,anti_sdiff hs h₅⟩
  apply Subset.antisymm (union_subset sdiff_subset sdiff_subset)
  intro x hx
  by_cases ht : x ∈ U
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,fun h => (mem_sdiff.mp (hw h)).2 ht⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ht⟩)

theorem by_pairs (ha : SymmetricAtZero A) (ht : SymmetricAtZero T) (hz : 0 ∉ T)
    (he : T.card = 2*t) : (crossCodes A (moved T r)).card ≤ A.card*t := by
  obtain ⟨I,hi,hf,hc⟩ := free_selection hz he.ge
  have hd : Disjoint I (negs I) := disjoint_left.mpr (fun _ hx hy => hf _ hx (mem_negs.mp hy))
  have hT : both I = T := by
    refine eq_of_subset_of_card_le
      (union_subset hi (image_subset_iff.mpr (fun x hx => ht x (hi hx)))) ?_
    rw [both,card_union_of_disjoint hd,negs_size,hc,he,two_mul]
  have hs : crossCodes A (moved T r) ⊆ (A ×ˢ I).image (fun z => code (z.1 - r • z.2)) := by
    intro d he'
    obtain ⟨x,hx,y,hy',_,rfl⟩ := mem_cross.mp he'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
    rw [←hT,mem_both] at hy
    rcases hy with hy|hy
    · exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    exact mem_image.mpr ⟨(-x,-y),mem_product.mpr ⟨ha _ hx,hy⟩,by
      dsimp only;rw [smul_neg,neg_sub_neg,code_sub_swap]⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,hc]))

theorem even_tally (l : Layers A B h 1 v) (ha : SymmetricAtZero A) (hb : SymmetricAtZero B)
    (ht : SymmetricAtZero T) (hw : SymmetricAtZero W)
    (h₁ : T ⊆ roots h) (h₂ : W ⊆ layer h v) (h₃ : T.card = 2*t) (h₄ : W.card = 2*t)
    (hr : 0 < r) :
    (crossCodes (front A T r) (front B W r)).card ≤ h+A.card*t+B.card*t := by
  have hz : 0 ∉ T := fun hm => unit_ne (roots_unit l.pos (h₁ hm)) rfl
  have hz' : 0 ∉ W := fun hm => unit_ne (layer_unit l.pos l.unit' (h₂ hm)) rfl
  have h₅ := by_pairs (r := r) ha hw hz' h₄
  have h₆ := by_pairs (r := r) hb ht hz h₃
  have hs : crossCodes (front A T r) (front B W r) ⊆
      crossCodes A B ∪ crossCodes A (moved W r) ∪ crossCodes B (moved T r) := by
    intro d hd
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_cross.mp hd
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact mem_union_left _ (mem_union_left _ (mem_cross.mpr ⟨_,hx,_,hy,hn,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_cross.mpr ⟨_,hx,_,hy,hn,rfl⟩))
    · exact mem_union_right _ (mem_cross.mpr ⟨_,hy,_,hx,hn.symm,code_sub_swap ..⟩)
    apply mem_union_left
    apply mem_union_left
    obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
    have hm : x ≠ y := fun h => hn (h ▸ rfl)
    have h₇ := roots_unit l.pos (h₁ hxx)
    have h₈ := layer_unit l.pos l.unit' (h₂ hyy)
    rw [←smul_sub,code_smul _ hr.ne',l.angles,code_chord h₇ h₈ hm,
      mem_layer l.pos (neg_ne_zero.mpr (mul_ne_zero one_ne_zero (unit_ne l.unit')))]
    apply neg_eq
    rw [mul_pow,mul_pow,(mem_roots l.pos).mp (h₁ hxx),one_pow,(mem_layer l.pos
      (unit_ne l.unit')).mp (h₂ hyy)]
  apply (card_le_card hs).trans
  have hc := card_union_le (crossCodes A B) (crossCodes A (moved W r))
  have hf := card_union_le (crossCodes A B ∪ crossCodes A (moved W r)) (crossCodes B (moved T r))
  rw [l.length] at hc
  omega

end Duo

end Directions
