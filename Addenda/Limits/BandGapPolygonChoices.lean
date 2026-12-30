module

public import Addenda.Limits.BandGapPolygonPoint
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The exact number of unordered sets of additional points by divisor inversion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


/-- Unordered sets of exactly r new points with the indicated exact ambient order n. -/
def addedOrderSet (P : Finset ℂ) (r n : ℕ) : Set (Finset ℂ) :=
  {B : Finset ℂ | (Disjoint B P ∧ B.card = r) ∧ ExactOrder (P ∪ B) n}

theorem polygon_choices_sum (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k)
    (r : ℕ) :
    (∑ d ∈ k.divisors, (addedOrderSet P r (h*d)).ncard) = (h*k-P.card).choose r := by
  obtain ⟨A,⟨ha,hs⟩,_⟩ := (polygon_order_unique hp ho (Nat.mul_pos ho.1 hk)).mpr
    (dvd_mul_right _ _)
  have he := polygon_partition hp ho hk (fun B => P ∪ B)
    (fun _ => subset_union_left) (fun B => Disjoint B P ∧ B.card = r)
    ((A \ P).powersetCard r) (by
      intro B
      rw [mem_powersetCard,subset_sdiff,whole_extension_test hp ha hs subset_union_left,
        union_subset_iff]
      exact ⟨fun h => ⟨⟨h.1.2,h.2⟩,hs,h.1.1⟩,
        fun h => ⟨⟨h.2.2,h.1.1⟩,h.1.2⟩⟩)
  rw [card_powersetCard,card_sdiff_of_subset hs,whole_card ha] at he
  exact he

theorem polygon_choices_count (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k)
    (r : ℕ) :
    ((addedOrderSet P r (h*k)).ncard : ℤ) =
    ∑ a ∈ k.divisorsAntidiagonal, ArithmeticFunction.moebius a.1 *
      (((h*a.2-P.card).choose r : ℕ) : ℤ) := by
  let f := fun d => ((addedOrderSet P r (h*d)).ncard : ℤ)
  let g := fun d => (((h*d-P.card).choose r : ℕ) : ℤ)
  have hs (n : ℕ) (hn : 0 < n) : (∑ d ∈ n.divisors, f d) = g n := by
    unfold f g
    rw [← Nat.cast_sum,polygon_choices_sum hp ho hn r]
  have hh := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hs k hk
  simpa only [Int.cast_id,f,g] using hh.symm

end BandGap

end Directions
