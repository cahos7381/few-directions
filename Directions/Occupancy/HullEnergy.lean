module

public import Directions.Occupancy.HullMatches

/-!
# A weighted common-neighbour inequality for consecutive triples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

theorem weighted {α β : Type*} [DecidableEq β]
    (I : Finset α) (U : Finset β) (N : α → Finset β) (w : β → ℕ)
    (hs : ∀ i ∈ I, N i ⊆ U) :
    (∑ i ∈ I, ∑ t ∈ N i, w t)^2 ≤ (∑ t ∈ U, (w t)^2) *
      ∑ i ∈ I, ∑ j ∈ I, (N i ∩ N j).card := by
  have he : ∑ i ∈ I, ∑ t ∈ N i, w t =
      ∑ t ∈ U, w t * (I.filter fun i => t ∈ N i).card := by
    calc
      _ = ∑ i ∈ I, ∑ t ∈ U, if t ∈ N i then w t else 0 := by
        apply sum_congr rfl
        intro i hi
        have h : U.filter (fun t => t ∈ N i) = N i := by
          ext t
          rw [mem_filter, and_iff_right_of_imp (fun h => hs i hi h)]
        rw [←sum_filter,h]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [he,←Incidence.count_pairs I U N hs]
  exact sum_mul_sq_le_sq_mul_sq U w _

variable {S O : Finset ℂ} {I : Finset ℕ} {i L q : ℕ}

namespace Polygon

variable (a : Polygon S)

def scoreSum (I : Finset ℕ) (O : Finset ℂ) (L : ℕ) :=
  ∑ i ∈ I, ∑ p ∈ O, a.score L p i

theorem score_low (ho : O ⊆ S) (h₀ : a.v 0 ∉ O)
    (hi : ∀ i ∈ I, i+2 < S.card) (L : ℕ) :
    O.card * (I.card*L+2*S.card) ≤ a.scoreSum I O L +
      O.card * (3*L+2*((slopeSet S).card+3)) := by
  have hh (p) (hp : p ∈ O) := a.score_budget (ho hp) (fun e => h₀ (e ▸ hp)) hi L
  have h := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at h
  exact h

theorem common_le (hI : ∀ i ∈ I, i+2 < S.card)
    (hq : ∀ i ∈ I, ∀ j ∈ I, det (a.edge i) (a.edge j) ≠ 0 →
       (a.row O L i ∩ a.row O L j).card ≤ q) (hi : i ∈ I) :
    ∑ j ∈ I, (a.row O L i ∩ a.row O L j).card ≤ 2*O.card + I.card*q := by
  let f := fun j => (a.row O L i ∩ a.row O L j).card
  let P := fun j => det (a.edge i) (a.edge j) = 0
  rw [←sum_filter_add_sum_filter_not I P f]
  have ha : (a.row O L i).card ≤ O.card :=
    card_image_le.trans (card_filter_le ..)
  refine Nat.add_le_add ?_ ?_
  · exact (sum_le_card_nsmul _ f O.card
      (fun j _ => (card_le_card inter_subset_left).trans ha)).trans
      (Nat.mul_le_mul_right _ (a.parallel_le hI hi))
  exact (sum_le_card_nsmul _ f q (fun j hj =>
    hq i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2)).trans
    (Nat.mul_le_mul_right _ (card_filter_le ..))

theorem score_high (ho : O ⊆ S) (hI : ∀ i ∈ I, i+2 < S.card)
    (hq : ∀ i ∈ I, ∀ j ∈ I, det (a.edge i) (a.edge j) ≠ 0 →
       (a.row O L i ∩ a.row O L j).card ≤ q) :
    (a.scoreSum I O L)^2 ≤ (slopeSet S).card*norm2 L * (I.card*(2*O.card+I.card*q)) := by
  have he : a.scoreSum I O L = ∑ i ∈ I, ∑ t ∈ a.row O L i, weight L t :=
    sum_congr rfl (fun i hi => (a.row_sum ho (hI i hi) L).symm)
  rw [he,←weight_sum]
  refine (weighted I _ _ _ (fun i hi => a.row_sub ho (hI i hi))).trans (Nat.mul_le_mul_left _ ?_)
  exact sum_le_card_nsmul _ _ _ (fun i => a.common_le hI hq)

theorem energy (ho : O ⊆ S) (h₀ : a.v 0 ∉ O) (hI : ∀ i ∈ I, i+2 < S.card)
    (hq : ∀ i ∈ I, ∀ j ∈ I, det (a.edge i) (a.edge j) ≠ 0 →
       (a.row O L i ∩ a.row O L j).card ≤ q) :
    (O.card * (I.card*L+2*S.card-(3*L+2*((slopeSet S).card+3))))^2 ≤
      (slopeSet S).card*norm2 L * (I.card*(2*O.card+I.card*q)) := by
  apply le_trans _ (a.score_high ho hI hq)
  apply Nat.pow_le_pow_left
  rw [Nat.mul_sub]
  have := a.score_low ho h₀ hI L
  omega

end Polygon

end Corners

end Directions
