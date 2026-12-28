module

public import Directions.NearMinimum.RimFamily
public import Directions.Occupancy.DivisorFormula

/-!
# A divisor sum for the centred classes

Order k contributes φ(k)/2 oriented ratios. The exceptional ratio
has full order and weight one.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon

variable {a k : ℕ}

theorem order_count (ho : Odd a) (hd : k ∣ a) (hn : k ≠ 1) :
    ((upper a).filter (fun d => orderOf d = k)).card = k.totient / 2 := by
  have hinv (x : ℂ) (hx : x ∈ roots a) : orderOf x⁻¹ = orderOf x := by
    rw [inv_eq_of_mul_eq_one_right (unit_conj (roots_unit ho.pos hx))]
    exact IsPrimitiveRoot.iff_orderOf.mp
      ((IsPrimitiveRoot.orderOf x).map_of_injective (f := conj) (starRingEnd ℂ).injective)
  let S := (upper a).filter (fun d => orderOf d = k)
  have he : S ∪ S.image (· ⁻¹) = (roots a).filter (fun d => orderOf d = k) := by
    refine Subset.antisymm (union_subset ?_ (image_subset_iff.mpr ?_)) ?_
    · intro x hx
      exact mem_filter.mpr ⟨top_mem (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    · intro x hx
      obtain ⟨hu,hx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨inv_mem_roots ho.pos (top_mem hu),by rwa [hinv _ (top_mem hu)]⟩
    intro x hx
    obtain ⟨hr,hx⟩ := mem_filter.mp hx
    have ht : x ∈ puncture a := mem_erase.mpr ⟨by rintro rfl; simp [hn.symm] at hx,hr⟩
    rcases choose_upper ho ht with hu|hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hx⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨hu,by rwa [hinv _ hr]⟩,inv_inv _⟩)
  have hj : Disjoint S (S.image (· ⁻¹)) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    have h1 := (mem_filter.mp (mem_filter.mp hx).1).2
    obtain ⟨ht,h2⟩ := mem_filter.mp (mem_filter.mp hy).1
    rw [inv_im ho ht] at h1
    exact (neg_neg_of_pos h2).not_gt h1
  rw [← roots_of_order ho.pos hd,← he,card_union_of_disjoint hj,
    card_image_of_injective _ inv_injective]
  change S.card = (S.card + S.card) / 2
  omega

def divisorSum (a : ℕ) := ∑ k ∈ a.divisors.erase 1, (k.totient / 2) * weight (a/k)

theorem sum_eq (ho : Odd a) : (∑ d ∈ upper a, contribution a d) = divisorSum a := by
  have hm (d) (hd : d ∈ upper a) : orderOf d ∈ a.divisors.erase 1 := by
    have h := step ho hd
    have := h.big
    exact mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨h.dvd,ho.pos.ne'⟩⟩
  rw [← sum_fiberwise_of_maps_to (g := orderOf) hm (contribution a),divisorSum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hn,hd⟩ := mem_erase.mp hk
  rw [← order_count ho (Nat.mem_divisors.mp hd).1 hn]
  exact sum_const_nat (fun c hc => by rw [contribution,(mem_filter.mp hc).2])

theorem model_count (ho : Odd a) (ha : 5 ≤ a) :
    (families a (admissible a)).Finite ∧
    (families a (admissible a)).ncard + 1 = divisorSum a := by
  rw [← sum_eq ho]
  exact family_count ho ha

end EvenRim

end Directions
