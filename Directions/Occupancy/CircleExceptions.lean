module

public import Directions.Occupancy.Exceptions
public import Directions.Occupancy.Fan

/-!
# Amplifying a positive fraction on a circle to all but boundedly many points

Here the first variable of the rational graph ranges over circle vertices,
and the second over the exceptional points. Simultaneously negating both
parameters is the only possible ambiguity. This step has no hypothesis
about the location of the centre.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

variable {A B P : Finset ℂ} {a b p q : ℂ} {C : ℕ}

theorem first_circle_same (ha : a ≠ 0) (he : circleRatio a 1 p = circleRatio b 1 q) :
    (b, q) = (a, p) ∨ (b, q) = (-a, -p) := by
  have hsq : b ^ 2 = a ^ 2 := by simpa [circleRatio] using congrArg Ratio.b he.symm
  have hprod : b * q = a * p := congrArg Ratio.a he.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hb
  · exact Or.inl (Prod.ext rfl (mul_left_cancel₀ ha hprod))
  · subst b
    exact Or.inr (Prod.ext rfl (mul_left_cancel₀ (neg_ne_zero.mpr ha)
      (hprod.trans (neg_mul_neg a p).symm)))

theorem first_circle_hits (hg : General P) (hs : A ⊆ P)
    (hu : ∀ t ∈ A, ‖t‖ = 1) (ha : a ∈ A) (hp : p ∈ P) (hn : p ∉ A) :
    Hits (Ratio.chartRel wrap (circleRatio a 1 p))
      (((codes P).image (-·)).image chart) ((codes P).image chart) (A.card - 3) := by
  have ht : A.erase a ⊆ P := (erase_subset ..).trans hs
  have hnp : p ∉ A.erase a := fun h => hn (mem_erase.mp h).2
  by_cases hsize : 3 ≤ A.card
  · refine circleRatio_hits (T := A.erase a) (by rw [card_erase_of_mem ha]; omega)
      (hu _ ha) norm_one (fun _ h => hu _ (mem_erase.mp h).2) hnp
      (hg.fan_injective hp ht hnp) ?_ ?_
    · intro t h
      obtain ⟨hne, hm⟩ := mem_erase.mp h
      refine mem_image.mpr ⟨_, code_sub_mem (hs ha) (hs hm) hne.symm, ?_⟩
      rw [code_chord (hu _ ha) (hu _ hm) hne.symm, neg_neg]
    · intro t h
      rw [one_mul]
      exact code_sub_mem (ht h) hp (fun he => hnp (he ▸ h))
  · exact ⟨∅, empty_subset _, by simp; omega, by simp⟩

theorem circle_exception_bound (hc : 0 < C)
    (hg : General P) (hs : A ⊆ P) (hb : B ⊆ P)
    (hu : ∀ t ∈ A, ‖t‖ = 1) (he : ∀ p ∈ B, ‖p‖ ≠ 1)
    (ha : 512 ≤ A.card) (hn : P.card ≤ C * A.card)
    (hm : (codes P).card ≤ 2 * P.card) : B.card ≤ exceptionBound C := by
  let F (x : ℂ × ℂ) := circleRatio x.1 1 x.2
  let I := (A ×ˢ B).image F
  have hi : A.card * B.card ≤ 2 * I.card := by
    rw [← card_product]
    exact at_most_two (fun x => (-x.1, -x.2))
      (fun _ hx _ _ h => first_circle_same (unit_ne (hu _ (mem_product.mp hx).1)) h)
  have good : ∀ f ∈ I, f.Good := by
    intro f hf
    obtain ⟨⟨a, p⟩, hx, rfl⟩ := mem_image.mp hf
    obtain ⟨ha', hp⟩ := mem_product.mp hx
    exact circleRatio_good (unit_ne (hu _ ha')) one_ne_zero (he _ hp)
  refine exceptions (R := Ratio.chartRel wrap) hc ha hn hm
    (X := ((codes P).image (-·)).image chart) (Y := (codes P).image chart)
    (card_image_le.trans card_image_le) card_image_le hi ?_
    (fun f _ => Ratio.complex_orderable f) (Ratio.chart_rigid wrap_injective good)
  intro f hf
  obtain ⟨⟨a, p⟩, hx, rfl⟩ := mem_image.mp hf
  obtain ⟨ha', hp⟩ := mem_product.mp hx
  exact first_circle_hits hg hs hu ha' (hb hp) (fun h => he p hp (hu _ h))

/-- The full set of points on the specified unit circle. -/
def onCircle (P : Finset ℂ) := P.filter (fun z => ‖z‖ = 1)

theorem onCircle_unit (P : Finset ℂ) : ∀ z ∈ onCircle P, ‖z‖ = 1 :=
  fun _ h => (mem_filter.mp h).2

theorem onCircle_large (hc : 0 < C) (hg : General P)
    (ha : 512 ≤ (onCircle P).card) (hn : P.card ≤ C * (onCircle P).card)
    (hm : (codes P).card ≤ 2 * P.card) :
    P.card ≤ (onCircle P).card + exceptionBound C := by
  have hs : onCircle P ⊆ P := filter_subset _ _
  have hb : ∀ p ∈ P \ onCircle P, ‖p‖ ≠ 1 :=
    fun _ hp hu => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hu⟩)
  have he := circle_exception_bound hc hg hs sdiff_subset (onCircle_unit P) hb ha hn hm
  rw [card_sdiff_of_subset hs] at he
  omega

end Directions
