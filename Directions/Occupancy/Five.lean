module

public import Directions.Occupancy.Exterior
public import Directions.Occupancy.Branches
public import Directions.Occupancy.GapSeven
public import Directions.Occupancy.HullFull

/-!
# The geometric reduction with only five directions saved

In the narrow remaining strips, an exceptional pair outside the centred
model forces central symmetry, and hence precludes a unique interior point.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P V A : Finset ℂ} {p : ℂ} {C : ℕ}

theorem hyperbola_with_centre (hg : General P) (hz : 0 ∈ P)
    (hs : A ⊆ P) (ha : ∀ t ∈ A, Hyp t) (hn : 5 ≤ A.card) :
    2*A.card ≤ (codes P).card+1 := by
  let S := A.filter (fun x => 0 < x.re)
  let T := A.filter (fun x => ¬ 0 < x.re)
  have hst : S.card + T.card = A.card := card_filter_add_card_filter_not _
  have hS : S ⊆ A := filter_subset _ _
  have hT : T ⊆ A := filter_subset _ _
  have hpos : ∀ x ∈ S, 0 < x.re := fun _ hx => (mem_filter.mp hx).2
  have hneg : ∀ x ∈ T, 0 < -x.re := by
    intro x hx
    exact neg_pos.mpr ((le_of_not_gt (mem_filter.mp hx).2).lt_of_ne (ha _ (hT hx)).re_ne_zero)
  let D := inverseAxis P
  let Dp := D.filter (fun r => 0 < r)
  let Dn := D.filter (fun r => ¬0 < r)
  let E := Dn.image (-·)
  have hall : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x.re*y.re ∈ D := by
    intro x hx y hy hn
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (code_sub_mem (hs hx) (hs hy) hn),
      (ha _ hx).slope (ha _ hy) hn⟩
  have hsq : ∀ x ∈ A, x.re^2 ∈ E := by
    intro x hx
    have hu := ha _ hx
    have hin : -x.re^2 ∈ D := by
      have h0 : x ≠ 0 := fun he => hu.re_ne_zero (by rw [he,zero_re])
      refine mem_image.mpr ⟨_,mem_image_of_mem _ (code_sub_mem (hs hx) hz h0),?_⟩
      rw [sub_zero,chart_inverse_slope hu.im_ne_zero,div_eq_iff hu.im_ne_zero]
      unfold Hyp at hu
      linear_combination x.re*hu
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hin,not_lt.mpr (neg_nonpos.mpr (sq_nonneg _))⟩,
      neg_neg _⟩
  have hbr : Branches.Both Dp E S T re (fun x => -x.re) := by
    refine ⟨⟨hpos,fun _ hx _ hy => (ha _ (hS hx)).eq (ha _ (hS hy)),?_,
      fun x hx => hsq x (hS hx)⟩,⟨hneg,?_,?_,?_⟩,?_,?_⟩
    · intro x hx y hy hne
      exact mem_filter.mpr ⟨hall x (hS hx) y (hS hy) hne,mul_pos (hpos _ hx) (hpos _ hy)⟩
    · exact fun _ hx _ hy he => (ha _ (hT hx)).eq (ha _ (hT hy)) (neg_inj.mp he)
    · intro x hx y hy hne
      exact mem_filter.mpr ⟨by rw [neg_mul_neg]; exact hall _ (hT hx) _ (hT hy) hne,
        mul_pos (hneg _ hx) (hneg _ hy)⟩
    · intro x hx
      rw [neg_sq]
      exact hsq _ (hT hx)
    · intro x hx y hy he
      have hxy : x = -y := (ha _ (hS hx)).eq (ha _ (hT hy)).neg (by rwa [neg_re])
      have h0 : y ≠ 0 := fun he => (ha _ (hT hy)).re_ne_zero (by rw [he,zero_re])
      exact Filling.no_centre hg (hs (hT hy)) (hxy ▸ hs (hS hx)) h0 hz
    · intro x hx y hy
      have hy' := neg_pos.mp (hneg _ hy)
      have hn : x ≠ y := fun he => (hy'.trans (hpos _ hx)).ne (by rw [he])
      exact mem_image.mpr ⟨x.re*y.re,mem_filter.mpr ⟨hall _ (hS hx) _ (hT hy) hn,
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos _ hx).le hy'.le)⟩,(mul_neg ..).symm⟩
  have hb := hbr.total (by omega)
  have he : E.card = Dn.card := card_image_of_injective _ neg_injective
  have hd : Dp.card + Dn.card = D.card := card_filter_add_card_filter_not _
  have hle : D.card ≤ (codes P).card := card_image_le.trans card_image_le
  omega

theorem hyperbola_strong (hg : General P) (hn : 6 ≤ P.card)
    (hh : ∀ x ∈ P, x = 0 ∨ Hyp x) : 2*P.card ≤ (lines P).card+4 := by
  rw [card_lines]
  by_cases hz : 0 ∈ P
  · have hc := card_erase_of_mem hz
    have ht : ∀ x ∈ P.erase 0, Hyp x :=
      fun x hx => (hh x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
    have := hyperbola_with_centre hg hz (erase_subset ..) ht (by omega)
    omega
  exact hyper_lower (fun t ht => (hh _ ht).resolve_left (fun he => hz (he ▸ ht)))

theorem Alternatives.five (ha : Alternatives P) (hg : General P)
    (hn : 58 ≤ P.card) (hm : (lines P).card + 5 ≤ 2*P.card) :
    DiscType P ∨ ∃ p h, Outlying P p h ∧ Even h ∧ 0 ∉ P ∧ ∀ x ∈ P, -x ∈ P := by
  rcases ha with hd | hp | hh | ⟨p,h,ho⟩
  · exact Or.inl hd
  · rw [card_lines] at hm
    have := para_lower hp
    omega
  · have := hyperbola_strong hg (by omega) hh
    omega
  exact Or.inr ⟨p,h,ho,ho.symmetric hg hn hm⟩

theorem sevenThreshold_large (hc : 0 < C) : 10^6 ≤ sevenThreshold C :=
  (show 10^6 ≤ 60000000000000*C by omega).trans (threshold_base hc)

/-- The centred ellipse reduction holds through 2n−5 for a unique interior point. -/
theorem single_five (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P p) (hm : (lines P).card+5 ≤ 2*P.card) :
    CentredEllipse P p := by
  obtain ⟨F,hF⟩ := Corners.single_full hg hi hn (by omega)
  rcases hF.five (hg.image_affine F) (by rw [card_image_of_injective _ F.injective]; omega)
      (by rwa [card_lines_affine,card_image_of_injective _ F.injective]) with hd | ⟨_,_,_,_,hz,hs⟩
  · have h : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem _ hx)⟩
    exact (h.nonvertex hi.1 hi.not_vertex).1
  · exact (no_unique_symmetric (hg.image_affine F) (hi.image_affine F) hz hs).elim

theorem off_centre_single_lower (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P p) (he : ¬CentredEllipse P p) :
    2*P.card ≤ (lines P).card+4 := by
  by_contra! h
  exact he (single_five hn hg hi (by omega))

end Directions
