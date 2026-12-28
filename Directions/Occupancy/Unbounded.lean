module

public import Directions.Occupancy.Amplify
public import Directions.Occupancy.OrderedProducts

/-!
# Ruling out the unbounded conics, uniformly in the affine map
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

variable {P A : Finset ℂ} {C : ℕ}

theorem unbounded_impossible (hc : 0 < C) (hn : coreThreshold C ≤ P.card)
    (hm : 5 * (codes P).card ≤ 8 * P.card) (hs : A ⊆ P)
    (ha : P.card ≤ C * A.card) (he : (P \ A).card ≤ exceptionBound C)
    (hl : 2 * A.card ≤ (codes A).card + 4) : False := by
  rw [card_sdiff_of_subset hs] at he
  have := large_core_density hc hn ha (by omega) hm
  have := card_le_card (codes_mono hs)
  have := core_size hc hn ha
  omega

theorem exclude_unbounded (hc : 0 < C) (hn : coreThreshold C ≤ P.card)
    (hm : 5 * (lines P).card ≤ 8 * P.card) (hs : A ⊆ P)
    (ha : P.card ≤ C * A.card) (F : PlaneMap)
    (he : (∀ x ∈ A, Par (F x)) ∨ (∀ x ∈ A, Hyp (F x))) : False := by
  classical
  let Q := P.image F
  have hq : Q.card = P.card := card_image_of_injective _ F.injective
  have hq' : coreThreshold C ≤ Q.card := hn.trans_eq hq.symm
  have hm' : 5 * (codes Q).card ≤ 8 * Q.card := by
    rw [← card_lines, hq]
    unfold Q
    rwa [card_lines_affine]
  have hle : (codes Q).card ≤ 2 * Q.card := by omega
  have hsize (R : ℂ → Prop) [DecidablePred R] (hR : ∀ x ∈ A, R (F x)) :
      Q.card ≤ C * (Q.filter R).card := by
    have hsub : A.image F ⊆ Q.filter R := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ (hs hx), hR x hx⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ F.injective] at this
    exact hq.le.trans (ha.trans (Nat.mul_le_mul_left _ this))
  rcases he with hp | hh
  · have hx := hsize Par hp
    have hu : ∀ x ∈ Q.filter Par, Par x := fun _ ht => (mem_filter.mp ht).2
    have hv : ∀ x ∈ Q \ Q.filter Par, ¬Par x :=
      fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
    have := core_size hc hq' hx
    have hb := parabola_exception_bound hc (filter_subset _ _) sdiff_subset hu hv
      (by omega) hx hle
    exact unbounded_impossible hc hq' hm' (filter_subset _ _) hx hb
      ((para_lower hu).trans (by omega))
  · have hx := hsize Hyp hh
    have hu : ∀ x ∈ Q.filter Hyp, Hyp x := fun _ ht => (mem_filter.mp ht).2
    have hv : ∀ x ∈ Q \ Q.filter Hyp, ¬Hyp x :=
      fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
    have := core_size hc hq' hx
    have hb := hyperbola_exception_bound hc (filter_subset _ _) sdiff_subset hu hv
      (by omega) hx hle
    exact unbounded_impossible hc hq' hm' (filter_subset _ _) hx hb (hyper_lower hu)

end Directions
