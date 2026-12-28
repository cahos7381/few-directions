module

public import Directions.Occupancy.Ellipse
public import Directions.Occupancy.CircleExceptions

/-!
# Combining the two grid arguments for a positive proportion on an ellipse
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

def coreThreshold (C : ℕ) :=
  C * (circleThreshold + 80 * exceptionBound C + 512)

variable {C n a m : ℕ} {S P : Finset ℂ} {p : ℂ}

theorem core_size (hc : 0 < C) (hn : coreThreshold C ≤ n) (hs : n ≤ C * a) :
    circleThreshold + 80 * exceptionBound C + 512 ≤ a :=
  Nat.le_of_mul_le_mul_left (hn.trans hs) hc

theorem large_core_density (hc : 0 < C) (hn : coreThreshold C ≤ n) (hs : n ≤ C * a)
    (he : n ≤ a + exceptionBound C) (hm : 5 * m ≤ 8 * n) :
    50 * m ≤ 81 * a := by
  have := core_size hc hn hs
  omega

theorem many_on_ellipse (hc : 0 < C) (hn : coreThreshold C ≤ P.card)
    (hg : General P) (hm : 5 * (lines P).card ≤ 8 * P.card)
    (hs : S ⊆ P) (he : OnEllipse S) (ha : P.card ≤ C * S.card) :
    ∃ T ⊆ P, OnEllipse T ∧ circleThreshold ≤ T.card ∧ 50 * (lines P).card ≤ 81 * T.card := by
  obtain ⟨F, hF⟩ := he
  let Q := P.image F
  have hQ : Q.card = P.card := card_image_of_injective _ F.injective
  have hS : S.image F ⊆ onCircle Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem F (hs hx), hF _ hx⟩
  have hle := card_le_card hS
  rw [card_image_of_injective _ F.injective] at hle
  have hsize := ha.trans (Nat.mul_le_mul_left _ hle)
  have ha' := core_size hc hn hsize
  have hm' : (codes Q).card ≤ 2 * Q.card := by
    rw [hQ, ← card_lines, show Q = P.image F from rfl, card_lines_affine]
    omega
  have hb := onCircle_large (P := Q) hc (hg.image_affine F) (by omega) (hQ.le.trans hsize) hm'
  rw [hQ] at hb
  have ht : (onCircle Q).image F.symm ⊆ P := by
    rw [← image_affine_symm F P]
    exact image_mono _ (filter_subset _ _)
  refine ⟨_, ht, ⟨F, ?_⟩, by rw [card_image_of_injective _ F.symm.injective]; omega, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [AffineEquiv.apply_symm_apply]
    exact onCircle_unit _ _ hx
  · rw [card_image_of_injective _ F.symm.injective]
    exact large_core_density hc hn hsize hb hm

theorem ellipse_core_centre (hc : 0 < C) (hn : coreThreshold C ≤ P.card)
    (hg : General P) (hp : p ∈ P) (hv : ¬Vertex P p)
    (hm : 5 * (lines P).card ≤ 8 * P.card)
    (hs : S ⊆ P) (he : OnEllipse S) (ha : P.card ≤ C * S.card) :
    CentredEllipse P p := by
  obtain ⟨T, ht, hT, ht', hd⟩ := many_on_ellipse hc hn hg hm hs he ha
  exact force_centred_ellipse hg hp hv ht hT ht' hd

theorem ellipse_core_classification (hc : 0 < C) (hn : coreThreshold C ≤ P.card)
    (hg : General P) (hi : SingleInterior P p) (hm : 5 * (lines P).card ≤ 8 * P.card)
    (hs : S ⊆ P) (he : OnEllipse S) (ha : P.card ≤ C * S.card) :
    ∃ h, InModel P p h := by
  obtain ⟨T, ht, hT, ht', hd⟩ := many_on_ellipse hc hn hg hm hs he ha
  exact ellipse_classification hg hi ht hT ht' hd hm

end Directions
