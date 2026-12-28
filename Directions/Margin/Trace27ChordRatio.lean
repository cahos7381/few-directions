module

public import Directions.Margin.Trace27ChordBasic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Counting lengths by quotients on the unit circle

Reflection identifies the upper and lower semicircles. Their common part
has one or two points in any nonempty quotient set.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise ComplexConjugate

namespace Directions.Chord

variable {P Q : Finset ℂ} {z w : ℂ}

private theorem chord_real_eq (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (he : ‖z - 1‖ = ‖w - 1‖) : z.re = w.re := by
  have ha : normSq (z - 1) = normSq (w - 1) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, he]
  rw [normSq_sub, normSq_sub, map_one (conj : ℂ →+* ℂ), mul_one, mul_one,
      normSq_eq_norm_sq z, normSq_eq_norm_sq w, hz, hw] at ha
  linarith

private theorem chord_upper_inj (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hp : 0 ≤ z.im) (hq : 0 ≤ w.im) (he : ‖z - 1‖ = ‖w - 1‖) : z = w := by
  have hr := chord_real_eq hz hw he
  have ha : normSq z = normSq w := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, hz, hw]
  rw [normSq_apply, normSq_apply, hr] at ha
  refine Complex.ext hr ?_
  nlinarith

private theorem ratio_image_card (hu : ∀ z ∈ Q, ‖z‖ = 1) (ho : 1 ∈ Q)
    (hc : ∀ z ∈ Q, z⁻¹ ∈ Q) :
    (Q.image (fun z => ‖z - 1‖)).card = Q.card / 2 + 1 := by
  let T := Q.filter fun z => 0 ≤ z.im
  have hT : T ⊆ Q := filter_subset ..
  have hU : T ∪ T⁻¹ = Q := by
    apply Subset.antisymm
    · intro z hz
      rcases mem_union.mp hz with ht|ht
      · exact hT ht
      obtain ⟨w,hw,rfl⟩ := mem_inv.mp ht
      exact hc _ (hT hw)
    intro z hz
    by_cases hp : 0 ≤ z.im
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hp⟩)
    apply mem_union_right _
    refine mem_inv.mpr ⟨z⁻¹,mem_filter.mpr ⟨hc z hz,?_⟩,inv_inv z⟩
    rw [Complex.inv_eq_conj (hu _ hz),conj_im]
    exact neg_nonneg.mpr (le_of_not_ge hp)
  have hI : T ∩ T⁻¹ ⊆ {1,-1} := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_inv.mp hb
    have hw₁ := hu w (hT hw)
    have hp := (mem_filter.mp ha).2
    have hq := (mem_filter.mp hw).2
    rw [Complex.inv_eq_conj hw₁,conj_im] at hp
    have he : w⁻¹ = w := by
      rw [Complex.inv_eq_conj hw₁]
      exact Complex.ext (conj_re _) (by rw [conj_im]; linarith)
    have hsq : w^2 = (1:ℂ)^2 := by
      rw [pow_two,one_pow]
      exact (congrArg (w * ·) he.symm).trans (mul_inv_cancel₀ (unit_ne hw₁))
    rw [he,mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have h₁ : (1:ℂ) ∈ T := mem_filter.mpr ⟨ho,by simp⟩
  have hP : 0 < (T ∩ T⁻¹).card :=
    card_pos.mpr ⟨1,mem_inter.mpr ⟨h₁,mem_inv.mpr ⟨1,h₁,inv_one⟩⟩⟩
  have hJ := (card_le_card hI).trans card_le_two
  have hN := card_union_add_card_inter T T⁻¹
  rw [hU,card_inv] at hN
  let F := fun z : ℂ => ‖z - 1‖
  have hE : Q.image F = T.image F := by
    apply Subset.antisymm _ (image_mono F hT)
    rw [←hU,image_union]
    apply union_subset (Subset.refl _)
    intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨w,hw,rfl⟩ := mem_inv.mp hz
    refine mem_image.mpr ⟨w,hw,?_⟩
    unfold F
    rw [Complex.inv_eq_conj (hu w (hT hw))]
    simpa only [map_sub,map_one] using (norm_conj (w-1)).symm
  have hF : Set.InjOn F ↑T := by
    intro z hz w hw he
    exact chord_upper_inj (hu _ (hT hz)) (hu _ (hT hw))
      (mem_filter.mp hz).2 (mem_filter.mp hw).2 he
  change (Q.image F).card = _
  rw [hE,card_image_of_injOn hF]
  omega

theorem length_div_one (z w : ℂ) (hw : ‖w‖ = 1) :
    ‖z / w - 1‖ = ‖z - w‖ := by
  rw [div_sub_one (unit_ne hw),norm_div,hw,div_one]

theorem lengths_of_unit (hu : ∀ z ∈ P, ‖z‖ = 1) :
    (lengths P).card = (P / P).card / 2 := by
  rcases P.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h,lengths]
  have hq : ∀ z ∈ P / P, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
    rw [norm_div,hu _ hx,hu _ hy,div_one]
  have ho : (1:ℂ) ∈ P / P := mem_div.mpr ⟨a,ha,a,ha,div_self (unit_ne (hu _ ha))⟩
  have hc : ∀ z ∈ P / P, z⁻¹ ∈ P / P := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
    exact mem_div.mpr ⟨y,hy,x,hx,(inv_div x y).symm⟩
  have he : (P / P).image (fun z => ‖z - 1‖) = insert 0 (lengths P) := by
    ext r
    constructor
    · intro hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
      rw [length_div_one x y (hu _ hy)]
      by_cases hxy : x = y
      · simp [hxy]
      exact mem_insert_of_mem (mem_lengths.mpr ⟨x,hx,y,hy,hxy,rfl⟩)
    intro hr
    rcases mem_insert.mp hr with rfl|ht
    · exact mem_image.mpr ⟨1,ho,by simp⟩
    obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_lengths.mp ht
    exact mem_image.mpr ⟨x/y,mem_div.mpr ⟨x,hx,y,hy,rfl⟩,length_div_one x y (hu _ hy)⟩
  have hn : 0 ∉ lengths P := by
    intro ht
    obtain ⟨x,_,y,_,hxy,hd⟩ := mem_lengths.mp ht
    exact hxy (sub_eq_zero.mp (norm_eq_zero.mp hd))
  have H := ratio_image_card hq ho hc
  rw [he,card_insert_of_notMem hn] at H
  exact Nat.add_right_cancel H

end Directions.Chord
