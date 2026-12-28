module

public import Directions.Occupancy.MixedEquality

/-!
# The sharp two-branch bound

Every configuration on a hyperbola with 2n−4 directions is centrally
symmetric. This excludes equality when there is one interior point.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {A : Finset ℂ}

theorem hyper_extremal (ha : ∀ x ∈ A, Hyp x) :
    2 * A.card ≤ (codes A).card + 4 ∧
    ((codes A).card + 4 ≤ 2 * A.card → Even A.card ∧ ∀ x ∈ A, -x ∈ A) := by
  rw [Nat.even_iff]
  let S := A.filter (fun x => 0 < x.re)
  let T := A.filter (fun x => ¬0 < x.re)
  have hs : S ⊆ A := filter_subset _ _
  have ht : T ⊆ A := filter_subset _ _
  have hpos : ∀ x ∈ S, 0 < x.re := fun _ hx => (mem_filter.mp hx).2
  have hneg : ∀ x ∈ T, 0 < -x.re := by
    intro x hx
    exact neg_pos.mpr ((le_of_not_gt (mem_filter.mp hx).2).lt_of_ne (ha _ (ht hx)).re_ne_zero)
  have hinjS : Set.InjOn Complex.re ↑S :=
    fun _ hx _ hy => (ha _ (hs hx)).eq (ha _ (hs hy))
  have hinjT : Set.InjOn (fun x : ℂ => -x.re) ↑T :=
    fun _ hx _ hy he => (ha _ (ht hx)).eq (ha _ (ht hy)) (neg_inj.mp he)
  let D := inverseAxis A
  let Dp := D.filter (fun r => 0 < r)
  let Dn := D.filter (fun r => ¬0 < r)
  have hall : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x.re * y.re ∈ D := by
    intro x hx y hy hn
    exact mem_image.mpr ⟨_, mem_image_of_mem _ (code_sub_mem hx hy hn),
      (ha _ hx).slope (ha _ hy) hn⟩
  have hposD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.re*y.re ∈ Dp := by
    intro x hx y hy hn
    exact mem_filter.mpr ⟨hall _ (hs hx) _ (hs hy) hn,mul_pos (hpos _ hx) (hpos _ hy)⟩
  have hnegD : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → -x.re * -y.re ∈ Dp := by
    intro x hx y hy hn
    exact mem_filter.mpr ⟨by rw [neg_mul_neg]; exact hall _ (ht hx) _ (ht hy) hn,
      mul_pos (hneg _ hx) (hneg _ hy)⟩
  have hS := ordered_restricted hinjS (op := (· * ·))
    (fun x hx _ _ h => mul_lt_mul_of_pos_left h (hpos x hx)) mul_comm hposD
  have hT := ordered_restricted hinjT (op := (· * ·))
    (fun x hx _ _ h => mul_lt_mul_of_pos_left h (hneg x hx)) mul_comm hnegD
  have hst : S.card + T.card = A.card := card_filter_add_card_filter_not _
  have hd : Dp.card + Dn.card = D.card := card_filter_add_card_filter_not _
  have hle : D.card ≤ (codes A).card := card_image_le.trans card_image_le
  rcases S.eq_empty_or_nonempty with h0 | hs'
  · rw [h0, card_empty] at hst; omega
  rcases T.eq_empty_or_nonempty with h0 | ht'
  · rw [h0, card_empty] at hst; omega
  have hm : ∀ x ∈ S, ∀ y ∈ T, x.re * -y.re ∈ Dn.image (-·) := by
    intro x hx y hy
    have hy' := neg_pos.mp (hneg _ hy)
    have hn : x ≠ y := fun he => (hy'.trans (hpos _ hx)).ne (by rw [he])
    exact mem_image.mpr ⟨x.re * y.re, mem_filter.mpr ⟨hall _ (hs hx) _ (ht hy) hn,
      not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos _ hx).le hy'.le)⟩, (mul_neg ..).symm⟩
  have hmix := positive_products hs' ht' hinjS hinjT hpos hneg hm
  have hc : (Dn.image (-·)).card = Dn.card := card_image_of_injective _ neg_injective
  refine ⟨by omega,fun h => ⟨by omega,?_⟩⟩
  have hne := card_pos.mpr hs'
  have hn := card_pos.mpr ht'
  have eq := same_parameters hs' ht' (by omega) hinjS hinjT hpos hneg hm (by omega)
    hposD hnegD (card_pos.mp (by omega)) (by omega)
  intro x hx
  by_cases hp : 0 < x.re
  · have h' := mem_image_of_mem Complex.re (show x ∈ S from mem_filter.mpr ⟨hx,hp⟩)
    rw [eq] at h'
    obtain ⟨y,hy,e⟩ := mem_image.mp h'
    have he : y = -x := (ha _ (ht hy)).eq (ha _ hx).neg (by rw [neg_re,← e,neg_neg])
    exact he ▸ ht hy
  have h' := mem_image_of_mem (fun t : ℂ => -t.re) (show x ∈ T from mem_filter.mpr ⟨hx,hp⟩)
  rw [← eq] at h'
  obtain ⟨y,hy,e⟩ := mem_image.mp h'
  have he : y = -x := (ha _ (hs hy)).eq (ha _ hx).neg e
  exact he ▸ hs hy

theorem hyper_parity (ha : ∀ x ∈ A, Hyp x) :
    2 * A.card ≤ (codes A).card + 4 ∧
    ((codes A).card + 4 ≤ 2 * A.card → Even A.card) :=
  ⟨(hyper_extremal ha).1,fun hm => ((hyper_extremal ha).2 hm).1⟩

theorem hyper_lower (ha : ∀ x ∈ A, Hyp x) :
    2 * A.card ≤ (codes A).card + 4 :=
  (hyper_extremal ha).1

end Directions
